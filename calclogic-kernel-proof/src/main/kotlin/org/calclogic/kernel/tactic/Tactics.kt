package org.calclogic.kernel.tactic

import org.calclogic.kernel.lambdacalculo.App
import org.calclogic.kernel.lambdacalculo.Const
import org.calclogic.kernel.lambdacalculo.Term
import org.calclogic.kernel.lambdacalculo.TypeVerificationException
import org.calclogic.kernel.lambdacalculo.TypedA
import org.calclogic.kernel.lambdacalculo.TypedApp
import org.calclogic.kernel.lambdacalculo.TypedD
import org.calclogic.kernel.lambdacalculo.TypedH
import org.calclogic.kernel.lambdacalculo.TypedS
import org.calclogic.kernel.parse.CombUtilities
import org.calclogic.kernel.proof.DeductionMethodImpl
import org.calclogic.kernel.spi.KernelContextHolder
import org.calclogic.kernel.spi.TheoryContext

/**
 * Standard LCF tactics and combinators over CalcLogic's TCB ([Term]).
 *
 * Every tactic obeys the de Bruijn criterion: a goal can only be discharged by
 * producing a kernel-checked [Term] (or an explicit `sorry` hole flagged on the session).
 */
object Tactics {

    const val SORRY_LABEL = "SORRY"

    private fun parseGoal(expr: String, user: String, ctx: TheoryContext): Term? {
        val raw = CombUtilities.getTerm(expr, user, ctx.symbols) ?: return null
        return if (raw.nPhi() > 0) TypedA(raw, user).type() else raw
    }

    /**
     * `intro` (Deduction Metatheorem, DE):
     * Transforms a goal `[H => Q = T]` or `[Q <= H = T]` into subgoal `[Q = T]`
     * with `[H = T]` added to `localHypotheses`. Its validator constructs a kernel-verified [TypedD].
     */
    fun intro(user: String = "lcf"): Tactic<Term> = Tactic { goal, ctx ->
        KernelContextHolder.withContext(ctx) {
            try {
                val goalTerm = parseGoal(goal.targetStatement, user, ctx)
                    ?: return@withContext TacticResult.Failure("Cannot parse goal statement", goal.targetStatement)

                val opId = try {
                    DeductionMethodImpl.mainOperatorId(goalTerm)
                } catch (_: Exception) {
                    return@withContext TacticResult.Failure(
                        "Goal is not an implication (=>) or consequence (<=)",
                        goal.targetStatement
                    )
                }
                if (opId != 2 && opId != 3) {
                    return@withContext TacticResult.Failure(
                        "intro requires implication (c_{2}) or consequence (c_{3}), found c_{$opId}",
                        goal.targetStatement
                    )
                }

                val hypEq = DeductionMethodImpl.extractAntecedent(goalTerm)
                val consEq = DeductionMethodImpl.extractConsequent(goalTerm)
                val subgoal = Goal(
                    targetStatement = consEq.toString(),
                    localHypotheses = goal.localHypotheses + hypEq.toString(),
                    theoryId = goal.theoryId
                )

                val deMethod = DeductionMethodImpl().apply {
                    setSymbolRegistry(ctx.symbols)
                    setTheoremRegistry(ctx.theorems)
                }

                TacticResult.Success(
                    subgoals = listOf(subgoal),
                    validate = { subProofs ->
                        val sub = subProofs.single()
                        KernelContextHolder.withContext(ctx) {
                            val closed = deMethod.finishedLinearRecursiveMethodProof(user, goalTerm, sub)
                            if (closed === sub && sub !is TypedD) {
                                throw IllegalStateException("Deduction (DE) failed to discharge hypothesis")
                            }
                            closed
                        }
                    }
                )
            } catch (e: Exception) {
                TacticResult.Failure("intro failed: ${e.message ?: e.javaClass.simpleName}")
            }
        }
    }

    /**
     * `assumption`: closes the current goal if it matches any active local hypothesis,
     * producing a [TypedH] leaf that will be discharged by the enclosing `intro` ([TypedD]).
     */
    fun assumption(user: String = "lcf"): Tactic<Term> = Tactic { goal, ctx ->
        KernelContextHolder.withContext(ctx) {
            val goalTerm = parseGoal(goal.targetStatement, user, ctx)
                ?: return@withContext TacticResult.Failure("Cannot parse goal statement", goal.targetStatement)
            val goalNorm = goalTerm.traducBD()

            for ((idx, hypStr) in goal.localHypotheses.withIndex()) {
                val hypTerm = parseGoal(hypStr, user, ctx) ?: continue
                if (hypTerm.traducBD() == goalNorm) {
                    val label = "H${idx + 1}"
                    val leaf = TypedH(hypTerm, label)
                    return@withContext TacticResult.Success(
                        subgoals = emptyList(),
                        validate = { leaf }
                    )
                }
            }
            TacticResult.Failure(
                "No active hypothesis matches goal",
                "goal=${goal.targetStatement}, hypotheses=${goal.localHypotheses}"
            )
        }
    }

    /**
     * `exact(proofTerm)`: closes the current goal with a pre-built [Term] whose proven type matches the goal.
     */
    fun exact(proofTerm: Term, user: String = "lcf"): Tactic<Term> = Tactic { goal, ctx ->
        KernelContextHolder.withContext(ctx) {
            val goalTerm = parseGoal(goal.targetStatement, user, ctx)
                ?: return@withContext TacticResult.Failure("Cannot parse goal statement", goal.targetStatement)
            val provenType = proofTerm.type()
                ?: return@withContext TacticResult.Failure("Provided proof term has no valid type")

            if (provenType.traducBD() != goalTerm.traducBD()) {
                return@withContext TacticResult.Failure(
                    "exact type mismatch",
                    "expected=${goalTerm.traducBD()}, actual=${provenType.traducBD()}"
                )
            }
            TacticResult.Success(subgoals = emptyList(), validate = { proofTerm })
        }
    }

    /**
     * `byTheorem(number)`: closes the current goal directly if a proved theorem/axiom with `number`
     * in the active theory matches the goal statement.
     */
    fun byTheorem(theoremNumber: String, user: String = "lcf"): Tactic<Term> = Tactic { goal, ctx ->
        KernelContextHolder.withContext(ctx) {
            val ref = ctx.theorems.findByNumber(theoremNumber, goal.theoryId)
                ?: return@withContext TacticResult.Failure("Theorem '$theoremNumber' not found in theory ${goal.theoryId}")
            val axTerm = CombUtilities.getTerm("A^{${ref.combinatorStatement}}", user, ctx.symbols)
                ?: return@withContext TacticResult.Failure("Failed to construct TypedA for theorem '$theoremNumber'")
            exact(axTerm, user).apply(goal, ctx)
        }
    }

    /**
     * `symmetry`: flips an equality goal `[P = Q]` into `[Q = P]` using [TypedS].
     */
    fun symmetry(user: String = "lcf"): Tactic<Term> = Tactic { goal, ctx ->
        KernelContextHolder.withContext(ctx) {
            val goalTerm = parseGoal(goal.targetStatement, user, ctx)
                ?: return@withContext TacticResult.Failure("Cannot parse goal statement", goal.targetStatement)
            if (goalTerm !is App || goalTerm.p !is App || (goalTerm.p as App).p !is Const) {
                return@withContext TacticResult.Failure("Goal is not an equality", goal.targetStatement)
            }
            val eqOp = (goalTerm.p as App).p as Const
            if (eqOp.id != 0) {
                return@withContext TacticResult.Failure("Goal is not an equality (=)", goal.targetStatement)
            }
            val lhs = goalTerm.q.body()
            val rhs = (goalTerm.p as App).q.body()
            if (rhs.containT()) {
                return@withContext TacticResult.Failure("Cannot apply symmetry to a truth judgment [P = T]")
            }
            val flipped = App(App(Const(0, "=", "x0->x0->p"), lhs), rhs).abstractEq(null)
            val subgoal = goal.copy(targetStatement = flipped.traducBD().toString())
            TacticResult.Success(
                subgoals = listOf(subgoal),
                validate = { subProofs ->
                    try {
                        TypedApp(TypedS(), subProofs.single())
                    } catch (e: TypeVerificationException) {
                        throw IllegalStateException("Symmetry validation failed: ${e.message}", e)
                    }
                }
            )
        }
    }

    /**
     * `sorry`: explicitly marks the current goal as an unfinished proof-sketch hole.
     * Preserves soundness by embedding a `TypedH(..., "SORRY")` marker so the kernel
     * always knows the resulting proof is incomplete (`containsAnyHypothesis() == true`).
     */
    fun sorry(user: String = "lcf"): Tactic<Term> = Tactic { goal, ctx ->
        KernelContextHolder.withContext(ctx) {
            val goalTerm = parseGoal(goal.targetStatement, user, ctx)
                ?: return@withContext TacticResult.Failure("Cannot parse goal statement", goal.targetStatement)
            val hole = TypedH(goalTerm, SORRY_LABEL)
            TacticResult.Success(subgoals = emptyList(), validate = { hole })
        }
    }

    /** Sequential combinator (`t1 ; t2`): applies `t1`, then applies `t2` to every produced subgoal. */
    fun Tactic<Term>.andThen(next: Tactic<Term>): Tactic<Term> = Tactic { goal, ctx ->
        when (val r1 = this.apply(goal, ctx)) {
            is TacticResult.Failure -> r1
            is TacticResult.Success -> {
                val allSubgoals = mutableListOf<Goal>()
                val childValidators = mutableListOf<Pair<Int, (List<Term>) -> Term>>()
                for (sg in r1.subgoals) {
                    when (val r2 = next.apply(sg, ctx)) {
                        is TacticResult.Failure -> return@Tactic r2
                        is TacticResult.Success -> {
                            allSubgoals.addAll(r2.subgoals)
                            childValidators.add(r2.subgoals.size to r2.validate)
                        }
                    }
                }
                TacticResult.Success(
                    subgoals = allSubgoals,
                    validate = { flatProofs ->
                        var offset = 0
                        val midProofs = childValidators.map { (count, validator) ->
                            val slice = flatProofs.subList(offset, offset + count)
                            offset += count
                            validator(slice)
                        }
                        r1.validate(midProofs)
                    }
                )
            }
        }
    }

    /** Fallback combinator (`t1 <|> t2`): tries `t1`, and if it fails, runs `t2`. */
    fun Tactic<Term>.orElse(fallback: Tactic<Term>): Tactic<Term> = Tactic { goal, ctx ->
        when (val r1 = this.apply(goal, ctx)) {
            is TacticResult.Success -> r1
            is TacticResult.Failure -> fallback.apply(goal, ctx)
        }
    }

    /** `try(t)`: applies `t`, succeeding with the unchanged goal if `t` fails. */
    fun tryTactic(tactic: Tactic<Term>): Tactic<Term> = Tactic { goal, ctx ->
        when (val r = tactic.apply(goal, ctx)) {
            is TacticResult.Success -> r
            is TacticResult.Failure -> TacticResult.Success(listOf(goal)) { it.single() }
        }
    }

    /** `repeat(t)`: applies `t` repeatedly (up to `maxDepth`) until it fails or closes all subgoals. */
    fun repeat(tactic: Tactic<Term>, maxDepth: Int = 32): Tactic<Term> = Tactic { goal, ctx ->
        if (maxDepth <= 0) {
            TacticResult.Success(listOf(goal)) { it.single() }
        } else {
            when (val r = tactic.apply(goal, ctx)) {
                is TacticResult.Failure -> TacticResult.Success(listOf(goal)) { it.single() }
                is TacticResult.Success -> {
                    if (r.subgoals.isEmpty()) {
                        r
                    } else {
                        r.andThenSubgoals(repeat(tactic, maxDepth - 1), ctx)
                    }
                }
            }
        }
    }

    private fun TacticResult.Success<Term>.andThenSubgoals(
        next: Tactic<Term>,
        ctx: TheoryContext
    ): TacticResult<Term> {
        val allSubgoals = mutableListOf<Goal>()
        val childValidators = mutableListOf<Pair<Int, (List<Term>) -> Term>>()
        for (sg in this.subgoals) {
            when (val r2 = next.apply(sg, ctx)) {
                is TacticResult.Failure -> {
                    allSubgoals.add(sg)
                    childValidators.add(1 to { it.single() })
                }
                is TacticResult.Success -> {
                    allSubgoals.addAll(r2.subgoals)
                    childValidators.add(r2.subgoals.size to r2.validate)
                }
            }
        }
        return TacticResult.Success(
            subgoals = allSubgoals,
            validate = { flatProofs ->
                var offset = 0
                val midProofs = childValidators.map { (count, validator) ->
                    val slice = flatProofs.subList(offset, offset + count)
                    offset += count
                    validator(slice)
                }
                this.validate(midProofs)
            }
        )
    }
}
