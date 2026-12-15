package org.calclogic.kernel.tactic

import org.calclogic.kernel.lambdacalculo.App
import org.calclogic.kernel.lambdacalculo.Bracket
import org.calclogic.kernel.lambdacalculo.Const
import org.calclogic.kernel.lambdacalculo.Sust
import org.calclogic.kernel.lambdacalculo.Term
import org.calclogic.kernel.lambdacalculo.TypeVerificationException
import org.calclogic.kernel.lambdacalculo.TypedA
import org.calclogic.kernel.lambdacalculo.TypedApp
import org.calclogic.kernel.lambdacalculo.TypedD
import org.calclogic.kernel.lambdacalculo.TypedH
import org.calclogic.kernel.lambdacalculo.TypedI
import org.calclogic.kernel.lambdacalculo.TypedL
import org.calclogic.kernel.lambdacalculo.TypedM
import org.calclogic.kernel.lambdacalculo.TypedS
import org.calclogic.kernel.lambdacalculo.Var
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
                            if (closed === sub || closed.usesHypothesis(hypEq)) {
                                throw IllegalStateException("Deduction (DE) failed to discharge hypothesis $hypEq")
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

            for ((idx, hypStr) in goal.localHypotheses.withIndex()) {
                val hypTerm = parseGoal(hypStr, user, ctx) ?: continue
                // Compare exact structure preserving free-variable identities (do NOT use traducBD,
                // which would falsely equate [p = T] with [q = T]!)
                if (hypTerm == goalTerm) {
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
     * `exact(proofTerm)`: closes the current goal with a pre-built [Term] whose proven type matches the goal
     * (preserving free-variable identities so `[q = T]` can never close `[p = T]`).
     */
    fun exact(proofTerm: Term, user: String = "lcf"): Tactic<Term> = Tactic { goal, ctx ->
        KernelContextHolder.withContext(ctx) {
            val goalTerm = parseGoal(goal.targetStatement, user, ctx)
                ?: return@withContext TacticResult.Failure("Cannot parse goal statement", goal.targetStatement)
            val provenType = proofTerm.type()
                ?: return@withContext TacticResult.Failure("Provided proof term has no valid type")

            if (!sameEqualityIgnoringOuterLambdaOrder(provenType, goalTerm)) {
                return@withContext TacticResult.Failure(
                    "exact type mismatch",
                    "expected=$goalTerm, actual=$provenType"
                )
            }
            TacticResult.Success(subgoals = emptyList(), validate = { proofTerm })
        }
    }

    internal fun sameEqualityIgnoringOuterLambdaOrder(a: Term, b: Term): Boolean {
        if (a == b) return true
        if (a is App && b is App && a.p is App && b.p is App) {
            val aOp = (a.p as App).p
            val bOp = (b.p as App).p
            if (aOp == bOp) {
                return a.q.body() == b.q.body() && (a.p as App).q.body() == (b.p as App).q.body()
            }
        }
        return false
    }

    private fun freshVarNotIn(term: Term): Var {
        val candidates = listOf(122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112) + (97..111).toList() + (65..90).toList()
        for (idx in candidates) {
            val v = Var(idx)
            if (!term.occur(v)) return v
        }
        return Var(998)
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
            val subgoal = goal.copy(targetStatement = flipped.toString())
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
     * `startFromLeft` (`SL`): composable one-sided proof entry point.
     *
     * - If the goal is `[P = true]` (`c_{8}`), reduces it to `[P = T]` via `M_3` (`S A^{= T c_{8}}`),
     *   enabling any second proof method (e.g. `intro()` / `DE`, `assumption()`, `directEquivalence()`)
     *   to be chosen immediately after Starting from One Side!
     * - If the goal is a general equality `[L = R]`, keeps `[L = R]` focused on `L` for `rw`/`simp`/`trans`.
     */
    fun startFromLeft(user: String = "lcf"): Tactic<Term> = Tactic { goal, ctx ->
        KernelContextHolder.withContext(ctx) {
            val goalTerm = parseGoal(goal.targetStatement, user, ctx)
                ?: return@withContext TacticResult.Failure("Cannot parse goal statement", goal.targetStatement)
            if (goalTerm !is App || goalTerm.p !is App || (goalTerm.p as App).p !is Const ||
                ((goalTerm.p as App).p as Const).id != 0
            ) {
                return@withContext TacticResult.Failure("startFromLeft requires an equality goal [L = R]", goal.targetStatement)
            }
            val lhs = goalTerm.q.body()
            val rhs = (goalTerm.p as App).q.body()
            if (rhs is Const && rhs.id == 8) {
                // [P = true] -> subgoal [P = T], validated via (subProof (S A^{= T c_{8}}))
                val truthGoal = App(App(Const(0, "=", "x0->x0->p"), Const(-1, "T", "p")), lhs).abstractEq(null)
                val subgoal = goal.copy(targetStatement = truthGoal.toString())
                TacticResult.Success(
                    subgoals = listOf(subgoal),
                    validate = { subProofs ->
                        KernelContextHolder.withContext(ctx) {
                            val tEqTrue = CombUtilities.getTerm("(S A^{= T c_{8}})", user, ctx.symbols)!!
                            TypedApp(subProofs.single(), tEqTrue)
                        }
                    }
                )
            } else {
                TacticResult.Success(subgoals = listOf(goal), validate = { it.single() })
            }
        }
    }

    /**
     * `startFromRight` (`SR`): flips `[L = R]` to `[R = L]` via `symmetry` and invokes [startFromLeft].
     */
    fun startFromRight(user: String = "lcf"): Tactic<Term> =
        symmetry(user).andThen(startFromLeft(user))

    /**
     * `directEquivalence` (`DS` on propositional equalities):
     * Transforms an equality goal `[P =_0 Q]` into `[ (P ≡ Q) = T ]` using Metatheorem 4 ([TypedM] id=4),
     * enabling Direct Method proofs on propositional equivalences.
     */
    fun directEquivalence(user: String = "lcf"): Tactic<Term> = Tactic { goal, ctx ->
        KernelContextHolder.withContext(ctx) {
            val goalTerm = parseGoal(goal.targetStatement, user, ctx)
                ?: return@withContext TacticResult.Failure("Cannot parse goal statement", goal.targetStatement)
            if (goalTerm !is App || goalTerm.p !is App || (goalTerm.p as App).p !is Const ||
                ((goalTerm.p as App).p as Const).id != 0
            ) {
                return@withContext TacticResult.Failure("directEquivalence requires an equality goal [P = Q]", goal.targetStatement)
            }
            val lhs = goalTerm.q.body()
            val rhs = (goalTerm.p as App).q.body()
            if (rhs.containT()) {
                return@withContext TacticResult.Failure("Goal is already a truth judgment [P = T]", goal.targetStatement)
            }
            val equivExpr = App(App(Const(1, "c_{1}", "p->p->p"), rhs), lhs)
            val truthGoal = App(App(Const(0, "=", "x0->x0->p"), Const(-1, "T", "p")), equivExpr).abstractEq(null)
            val subgoal = goal.copy(targetStatement = truthGoal.toString())
            TacticResult.Success(
                subgoals = listOf(subgoal),
                validate = { subProofs ->
                    KernelContextHolder.withContext(ctx) {
                        TypedM(4, 1, subProofs.single(), goalTerm.traducBD().toString(), user)
                    }
                }
            )
        }
    }

    /**
     * `rfl`: closes any reflexive propositional equality `[P =_0 P]` or `[P ≡ P = T]`
     * purely from core axioms (`p ≡ p = true` + `M_4`) without introducing extra axioms.
     */
    fun rfl(user: String = "lcf"): Tactic<Term> = Tactic { goal, ctx ->
        KernelContextHolder.withContext(ctx) {
            val goalTerm = parseGoal(goal.targetStatement, user, ctx)
                ?: return@withContext TacticResult.Failure("Cannot parse goal statement", goal.targetStatement)
            if (goalTerm !is App || goalTerm.p !is App || (goalTerm.p as App).p !is Const ||
                ((goalTerm.p as App).p as Const).id != 0
            ) {
                return@withContext TacticResult.Failure("rfl requires an equality goal", goal.targetStatement)
            }
            val lhs = goalTerm.q.body()
            val rhs = (goalTerm.p as App).q.body()

            // Case 1: [P =_0 P] (meta-equality of identical propositional terms)
            if (!rhs.containT() && lhs.traducBD() == rhs.traducBD()) {
                val pEqTrue = CombUtilities.getTerm(
                    "I^{[x_{113}:=$lhs]} A^{= (\\Phi_{(b,)} c_{1}) (\\Phi_{K} c_{8})}",
                    user,
                    ctx.symbols
                ) ?: return@withContext TacticResult.Failure("Cannot construct reflexivity axiom instance")
                val trueEqT = CombUtilities.getTerm("A^{= T c_{8}}", user, ctx.symbols)!!
                val equivIsT = TypedApp(pEqTrue, trueEqT) // equanimity: [true = (P ≡ P)] + [true = T] -> [(P ≡ P) = T]
                val proof = TypedM(4, 1, equivIsT, goalTerm.traducBD().toString(), user) // [P =_0 P]
                return@withContext TacticResult.Success(subgoals = emptyList(), validate = { proof })
            }

            // Case 2: [(P ≡ P) = T]
            if (rhs.containT() && lhs is App && lhs.p is App && (lhs.p as App).p is Const &&
                ((lhs.p as App).p as Const).id == 1 && lhs.q.traducBD() == (lhs.p as App).q.traducBD()
            ) {
                val pExpr = lhs.q
                val pEqTrue = CombUtilities.getTerm(
                    "I^{[x_{113}:=$pExpr]} A^{= (\\Phi_{(b,)} c_{1}) (\\Phi_{K} c_{8})}",
                    user,
                    ctx.symbols
                ) ?: return@withContext TacticResult.Failure("Cannot construct reflexivity axiom instance")
                val trueEqT = CombUtilities.getTerm("A^{= T c_{8}}", user, ctx.symbols)!!
                val proof = TypedApp(pEqTrue, trueEqT)
                return@withContext TacticResult.Success(subgoals = emptyList(), validate = { proof })
            }

            // Case 3: [(e =_{15} e) = T] (term-equality reflexivity)
            if (rhs.containT() && lhs is App && lhs.p is App && (lhs.p as App).p is Const &&
                ((lhs.p as App).p as Const).id == 15 && lhs.q.traducBD() == (lhs.p as App).q.traducBD()
            ) {
                val eExpr = lhs.q
                val reflAx = CombUtilities.getTerm("A^{= (\\Phi_{K} T) (\\Phi_{(b,)} c_{15})}", user, ctx.symbols)
                    ?: return@withContext TacticResult.Failure("Cannot construct term-equality reflexivity axiom")
                val reflType = reflAx.type()
                val boundVar = if (reflType is App && reflType.q is Bracket) {
                    (reflType.q as Bracket).x
                } else {
                    Var(120)
                }
                val inst = TypedI(Sust(listOf(boundVar), listOf(eExpr)))
                val proof = TypedApp(inst, reflAx)
                return@withContext TacticResult.Success(subgoals = emptyList(), validate = { proof })
            }

            TacticResult.Failure("rfl: sides are not identical", "lhs=$lhs, rhs=$rhs")
        }
    }

    /**
     * `congr` (structural congruence): reduces a congruence goal `[L = R]`, `[(L ≡ R) = T]`,
     * or `[(L =_{15} R) = T]` into one subgoal per structurally differing leaf, reassembling
     * a kernel-verified proof via Leibniz + transitivity.
     */
    fun congr(maxDepth: Int = 8, user: String = "lcf"): Tactic<Term> = CongruenceEngine.congr(maxDepth, user)

    /**
     * `introConj`: splits a conjunctive antecedent `[(H1 ∧ H2) => Q = T]` using Shunting (`3.65`)
     * and introduces both `H1` and `H2` as separate local hypotheses.
     */
    fun introConj(user: String = "lcf"): Tactic<Term> = Tactic { goal, ctx ->
        KernelContextHolder.withContext(ctx) {
            try {
                val goalTerm = parseGoal(goal.targetStatement, user, ctx)
                    ?: return@withContext TacticResult.Failure("Cannot parse goal statement", goal.targetStatement)
                val body = (goalTerm as? App)?.q?.body() as? App
                    ?: return@withContext TacticResult.Failure("Goal is not an implication", goal.targetStatement)
                val mainOp = ((body.p as? App)?.p as? Const)?.id
                if (mainOp != 2) {
                    return@withContext TacticResult.Failure("introConj requires implication (c_{2})", goal.targetStatement)
                }
                val ant = body.q as? App
                val antOp = ((ant?.p as? App)?.p as? Const)?.id
                if (antOp != 5) {
                    return@withContext TacticResult.Failure("Antecedent is not a conjunction (c_{5})", goal.targetStatement)
                }
                val h1 = ant.q
                val h2 = (ant.p as App).q
                val qBody = (body.p as App).q

                val h1Eq = App(App(Const(0, "=", "x0->x0->p"), Const(-1, "T", "p")), h1).abstractEq(null)
                val h2Eq = App(App(Const(0, "=", "x0->x0->p"), Const(-1, "T", "p")), h2).abstractEq(null)
                val qEq = App(App(Const(0, "=", "x0->x0->p"), Const(-1, "T", "p")), qBody).abstractEq(null)

                val subgoal = Goal(
                    targetStatement = qEq.toString(),
                    localHypotheses = goal.localHypotheses + h1Eq.toString() + h2Eq.toString(),
                    theoryId = goal.theoryId
                )

                TacticResult.Success(
                    subgoals = listOf(subgoal),
                    validate = { subProofs ->
                        KernelContextHolder.withContext(ctx) {
                            val sub = subProofs.single()
                            val d2 = TypedD(h2Eq, sub, user, ctx.symbols)   // [H2 => Q = T]
                            val d1 = TypedD(h1Eq, d2, user, ctx.symbols)    // [H1 => (H2 => Q) = T]
                            // Shunting (3.65): [(H1 /\ H2 => Q) = (H1 => (H2 => Q))]
                            // Match automatically via RewriteEngine so variable ordering is never hardcoded.
                            val axShunt = CombUtilities.getTerm(
                                "A^{= (\\Phi_{bb} (\\Phi_{bbb} \\Phi_{b} c_{2}) c_{2}) (\\Phi_{cbbb} c_{5} \\Phi_{bb} \\Phi_{bb} c_{2})}",
                                user,
                                ctx.symbols
                            )!!
                            val d1Lhs = (d1.type() as App).q.body()
                            val rwMatch = RewriteEngine.findRewrite(d1Lhs, axShunt, reverse = true, user = user, ctx = ctx)
                                ?: RewriteEngine.findRewrite(d1Lhs, axShunt, reverse = false, user = user, ctx = ctx)
                                ?: throw IllegalStateException("Shunting axiom failed to match $d1Lhs")
                            val res = TypedApp(rwMatch.stepProof, d1)
                            if (DeductionMethodImpl.isEquivTrueGoal(goalTerm)) {
                                TypedApp(res, CombUtilities.getTerm("(S A^{= T c_{8}})", user, ctx.symbols)!!)
                            } else {
                                res
                            }
                        }
                    }
                )
            } catch (e: Exception) {
                TacticResult.Failure("introConj failed: ${e.message ?: e.javaClass.simpleName}")
            }
        }
    }

    /** `intros`: repeatedly introduces conjunctive and simple implications (`repeat(introConj <|> intro)`). */
    fun intros(user: String = "lcf"): Tactic<Term> = repeat(introConj(user).orElse(intro(user)))

    /**
     * `have(lemmaStatement)`: Lean-style local lemma without polluting the global theorem library.
     *
     * Given goal `[Q = T]` and a lemma `[P = T]`:
     * - Subgoal 1: prove `[P = T]` under the current local hypotheses.
     * - Subgoal 2: prove `[Q = T]` with `[P = T]` added to `localHypotheses`.
     *
     * The validator discharges `P` via [TypedD] + Leibniz substitution `[P = true]` + `3.73 (true => Q = Q)`,
     * yielding a 100% TCB-verified proof of `[Q = T]` with zero leaked hypotheses.
     */
    fun have(lemmaStatement: String, user: String = "lcf"): Tactic<Term> = Tactic { goal, ctx ->
        KernelContextHolder.withContext(ctx) {
            val goalTerm = parseGoal(goal.targetStatement, user, ctx)
                ?: return@withContext TacticResult.Failure("Cannot parse goal statement", goal.targetStatement)
            val lemmaTerm = parseGoal(lemmaStatement, user, ctx)
                ?: return@withContext TacticResult.Failure("Cannot parse lemma statement", lemmaStatement)

            if (goalTerm !is App || !(goalTerm.p as App).q.containT()) {
                return@withContext TacticResult.Failure("have requires a truth goal [Q = T]", goal.targetStatement)
            }
            if (lemmaTerm !is App || !(lemmaTerm.p as App).q.containT()) {
                return@withContext TacticResult.Failure("have lemma must be a truth judgment [P = T]", lemmaStatement)
            }

            val qBody = goalTerm.q.body()
            val sg1 = Goal(lemmaTerm.toString(), goal.localHypotheses, goal.theoryId)
            val sg2 = Goal(goal.targetStatement, goal.localHypotheses + lemmaTerm.toString(), goal.theoryId)

            TacticResult.Success(
                subgoals = listOf(sg1, sg2),
                validate = { subProofs ->
                    KernelContextHolder.withContext(ctx) {
                        val pProof = subProofs[0] // [P = T]
                        val qGivenP = subProofs[1] // [Q = T] using TypedH(lemmaTerm)
                        val dProof = TypedD(lemmaTerm, qGivenP, user, ctx.symbols) // [P => Q = T]
                        val tEqTrue = CombUtilities.getTerm("(S A^{= T c_{8}})", user, ctx.symbols)!!
                        val pTrue = TypedApp(pProof, tEqTrue) // [P = true]
                        val z = freshVarNotIn(qBody)
                        val leibniz = TypedL(Bracket(z, App(App(Const(2, "c_{2}", "p->p->p"), qBody), z)))
                        val impEqTrueImp = TypedApp(leibniz, pTrue) // [(P => Q) = (true => Q)]
                        val trueImpIsT = TypedApp(impEqTrueImp, dProof) // equanimity: [(P => Q) = (true => Q)] + [(P => Q) = T] -> [(true => Q) = T]
                        // 3.73: [(true => Q) = Q] (LHS is true => Q, RHS is Q)
                        val ax373 = CombUtilities.getTerm(
                            "I^{[x_{112}:=$qBody]} A^{= \\Phi_{} (\\Phi_{cb} c_{8} c_{2})}",
                            user,
                            ctx.symbols
                        )!!
                        TypedApp(ax373, trueImpIsT) // [Q = T]
                    }
                }
            )
        }
    }

    /**
     * `applyTheorem(number)`: backward chaining against a proved theorem in the active theory.
     *
     * Stage 1 (exact match only, no variable instantiation): given a truth goal `[Q = T]` and a
     * theorem `[(H => Q') = T]` (implication `c_{2}`) whose consequent `Q'` equals `Q` (same
     * free-variable identities), reduces the goal to the single subgoal `[H = T]`. The validator
     * reuses the `have` derivation: Leibniz substitution of `[H = true]` into `λz. (z => Q)`,
     * equanimity with the theorem, then `3.73` to collapse `[true => Q = Q]`.
     */
    fun applyTheorem(theoremNumber: String, user: String = "lcf"): Tactic<Term> = Tactic { goal, ctx ->
        KernelContextHolder.withContext(ctx) {
            try {
                val goalTerm = parseGoal(goal.targetStatement, user, ctx)
                    ?: return@withContext TacticResult.Failure("Cannot parse goal statement", goal.targetStatement)
                if (goalTerm !is App || goalTerm.p !is App || !(goalTerm.p as App).q.containT()) {
                    return@withContext TacticResult.Failure("applyTheorem requires a truth goal [Q = T]", goal.targetStatement)
                }

                val ref = ctx.theorems.findByNumber(theoremNumber, goal.theoryId)
                    ?: return@withContext TacticResult.Failure("Theorem '$theoremNumber' not found in theory ${goal.theoryId}")
                val axTerm = CombUtilities.getTerm("A^{${ref.combinatorStatement}}", user, ctx.symbols)
                    ?: return@withContext TacticResult.Failure("Failed to construct TypedA for theorem '$theoremNumber'")

                val axType = axTerm.type()
                    ?: return@withContext TacticResult.Failure("Theorem '$theoremNumber' has no valid type")
                if (axType !is App || axType.p !is App || !(axType.p as App).q.containT()) {
                    return@withContext TacticResult.Failure(
                        "Theorem '$theoremNumber' is not a truth judgment [(H => Q) = T]",
                        axType.toString()
                    )
                }

                val impTerm = axType.q.body()
                if (impTerm !is App || impTerm.p !is App || (impTerm.p as App).p !is Const ||
                    ((impTerm.p as App).p as Const).id != 2
                ) {
                    return@withContext TacticResult.Failure(
                        "Theorem '$theoremNumber' conclusion is not an implication (c_{2})",
                        axType.toString()
                    )
                }

                val qBody = goalTerm.q.body()
                val antecedent = impTerm.q
                val consequent = (impTerm.p as App).q

                if (consequent != qBody) {
                    return@withContext TacticResult.Failure(
                        "Theorem '$theoremNumber' conclusion does not match goal",
                        "expected consequent=$qBody, actual=$consequent"
                    )
                }

                val hypEq = App(App(Const(0, "=", "x0->x0->p"), Const(-1, "T", "p")), antecedent).abstractEq(null)
                val subgoal = Goal(
                    targetStatement = hypEq.toString(),
                    localHypotheses = goal.localHypotheses,
                    theoryId = goal.theoryId
                )

                TacticResult.Success(
                    subgoals = listOf(subgoal),
                    validate = { subProofs ->
                        KernelContextHolder.withContext(ctx) {
                            val pProof = subProofs.single() // [H = T]
                            val dProof = axTerm // [(H => Q) = T]
                            val tEqTrue = CombUtilities.getTerm("(S A^{= T c_{8}})", user, ctx.symbols)!!
                            val pTrue = TypedApp(pProof, tEqTrue) // [H = true]
                            val z = freshVarNotIn(qBody)
                            val leibniz = TypedL(Bracket(z, App(App(Const(2, "c_{2}", "p->p->p"), qBody), z)))
                            val impEqTrueImp = TypedApp(leibniz, pTrue) // [(H => Q) = (true => Q)]
                            val trueImpIsT = TypedApp(impEqTrueImp, dProof) // equanimity
                            val ax373 = CombUtilities.getTerm(
                                "I^{[x_{112}:=$qBody]} A^{= \\Phi_{} (\\Phi_{cb} c_{8} c_{2})}",
                                user,
                                ctx.symbols
                            )!!
                            TypedApp(ax373, trueImpIsT) // [Q = T]
                        }
                    }
                )
            } catch (e: Exception) {
                TacticResult.Failure("applyTheorem failed: ${e.message ?: e.javaClass.simpleName}")
            }
        }
    }

    /**
     * `auto(maxDepth, user)`: bounded backtracking proof search for simple truth goals.
     *
     * Composes only existing tactics (`assumption`, `rfl`, `trivial`, `byTheorem`, `intros`,
     * `applyTheorem`), so every produced proof is still assembled by their `validate` closures
     * and verified by the TCB. Never invents proof terms, never throws, and fails fast via a
     * per-call node budget so unprovable goals are rejected quickly.
     */
    fun auto(maxDepth: Int = 4, user: String = "lcf"): Tactic<Term> = Tactic { goal, ctx ->
        KernelContextHolder.withContext(ctx) {
            val proof = try {
                search(goal, ctx, maxDepth, AutoBudget(), user)
            } catch (_: Exception) {
                null
            }
            if (proof != null) {
                TacticResult.Success(subgoals = emptyList(), validate = { proof })
            } else {
                TacticResult.Failure("auto: no proof found within depth", goal.targetStatement)
            }
        }
    }

    private class AutoBudget(private val max: Int = 2000) {
        var used = 0
            private set
        fun tick(): Boolean {
            if (used >= max) return false
            used++
            return true
        }
    }

    private fun search(
        goal: Goal,
        ctx: TheoryContext,
        depth: Int,
        budget: AutoBudget,
        user: String
    ): Term? {
        if (!budget.tick()) return null

        // 1. closers (assumption, rfl, trivial)
        for (closer in listOf(assumption(user), rfl(user), trivial(user))) {
            val result = attempt(closer, goal, ctx, budget) ?: continue
            val subProofs = if (result.subgoals.isEmpty()) emptyList()
                else solveAll(result.subgoals, ctx, depth, budget, user) ?: continue
            val proof = try { result.validate(subProofs) } catch (_: Exception) { continue }
            return proof
        }

        // 2. byTheorem(n) for every visible theorem
        for (ref in ctx.theorems.findAllProved(goal.theoryId)) {
            val result = attempt(byTheorem(ref.number, user), goal, ctx, budget) ?: continue
            val subProofs = if (result.subgoals.isEmpty()) emptyList()
                else solveAll(result.subgoals, ctx, depth, budget, user) ?: continue
            val proof = try { result.validate(subProofs) } catch (_: Exception) { continue }
            return proof
        }

        if (depth <= 0) return null

        // 3. intros, then recurse on its subgoal(s)
        val introsResult = attempt(intros(user), goal, ctx, budget)
        if (introsResult != null) {
            val subProofs = solveAll(introsResult.subgoals, ctx, depth - 1, budget, user)
            if (subProofs != null) {
                val proof = try { introsResult.validate(subProofs) } catch (_: Exception) { null }
                if (proof != null) return proof
            }
        }

        // 4. applyTheorem(n) for every visible theorem, recursing on resulting subgoals
        for (ref in ctx.theorems.findAllProved(goal.theoryId)) {
            val result = attempt(applyTheorem(ref.number, user), goal, ctx, budget) ?: continue
            val subProofs = solveAll(result.subgoals, ctx, depth - 1, budget, user) ?: continue
            val proof = try { result.validate(subProofs) } catch (_: Exception) { continue }
            return proof
        }

        return null
    }

    private fun solveAll(
        subgoals: List<Goal>,
        ctx: TheoryContext,
        depth: Int,
        budget: AutoBudget,
        user: String
    ): List<Term>? {
        val proofs = ArrayList<Term>(subgoals.size)
        for (sg in subgoals) {
            val proof = search(sg, ctx, depth, budget, user) ?: return null
            proofs.add(proof)
        }
        return proofs
    }

    private fun attempt(
        tactic: Tactic<Term>,
        goal: Goal,
        ctx: TheoryContext,
        budget: AutoBudget
    ): TacticResult.Success<Term>? {
        if (!budget.tick()) return null
        return try {
            when (val r = tactic.apply(goal, ctx)) {
                is TacticResult.Success -> r
                is TacticResult.Failure -> null
            }
        } catch (_: Exception) {
            null
        }
    }

    /**
     * `trans(middleExpr)`: Lean-style transitivity / `calc` step.
     * Splits an equality goal `[L = R]` into `[L = M]` and `[M = R]`, combined by `TypedApp`.
     */
    fun trans(middleExpr: String, user: String = "lcf"): Tactic<Term> = Tactic { goal, ctx ->
        KernelContextHolder.withContext(ctx) {
            val goalTerm = parseGoal(goal.targetStatement, user, ctx)
                ?: return@withContext TacticResult.Failure("Cannot parse goal statement", goal.targetStatement)
            if (goalTerm !is App || goalTerm.p !is App || (goalTerm.p as App).p !is Const ||
                ((goalTerm.p as App).p as Const).id != 0
            ) {
                return@withContext TacticResult.Failure("trans requires an equality goal [L = R]", goal.targetStatement)
            }
            val midTerm = CombUtilities.getTerm(middleExpr, user, ctx.symbols)
                ?: return@withContext TacticResult.Failure("Cannot parse middle expression", middleExpr)

            val lhs = goalTerm.q.body()
            val rhs = (goalTerm.p as App).q.body()
            val eq1 = App(App(Const(0, "=", "x0->x0->p"), midTerm), lhs).abstractEq(null)
            val eq2 = App(App(Const(0, "=", "x0->x0->p"), rhs), midTerm).abstractEq(null)
            TacticResult.Success(
                subgoals = listOf(goal.copy(targetStatement = eq1.toString()), goal.copy(targetStatement = eq2.toString())),
                validate = { subProofs ->
                    KernelContextHolder.withContext(ctx) {
                        TypedApp(subProofs[0], subProofs[1])
                    }
                }
            )
        }
    }

    /**
     * `trivial`: quick automatic closer trying `assumption`, `rfl`, or `intros ; assumption`.
     */
    fun trivial(user: String = "lcf"): Tactic<Term> =
        assumption(user)
            .orElse(rfl(user))
            .orElse(intros(user).andThen(assumption(user)))

    /** `sorry`: explicitly marks the current goal as an unfinished proof-sketch hole.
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

    /**
     * `idtac`: identity tactic. Never fails; it succeeds producing exactly one subgoal
     * equal to the input goal, and its validator is the identity on the single sub-proof
     * (`{ it.single() }`), so no proof term is invented and the TCB is untouched.
     * Useful as the neutral element of sequential composition (`idtac ; t`) and as a no-op step.
     */
    fun idtac(user: String = "lcf"): Tactic<Term> = Tactic { goal, _ ->
        TacticResult.Success(listOf(goal)) { it.single() }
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
