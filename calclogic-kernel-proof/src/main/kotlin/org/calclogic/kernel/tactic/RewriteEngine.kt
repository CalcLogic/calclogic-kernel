package org.calclogic.kernel.tactic

import org.calclogic.kernel.lambdacalculo.App
import org.calclogic.kernel.lambdacalculo.Bracket
import org.calclogic.kernel.lambdacalculo.Const
import org.calclogic.kernel.lambdacalculo.Sust
import org.calclogic.kernel.lambdacalculo.Term
import org.calclogic.kernel.lambdacalculo.TypeVerificationException
import org.calclogic.kernel.lambdacalculo.TypedA
import org.calclogic.kernel.lambdacalculo.TypedApp
import org.calclogic.kernel.lambdacalculo.TypedI
import org.calclogic.kernel.lambdacalculo.TypedL
import org.calclogic.kernel.lambdacalculo.TypedS
import org.calclogic.kernel.lambdacalculo.Var
import org.calclogic.kernel.parse.CombUtilities
import org.calclogic.kernel.spi.KernelContextHolder
import org.calclogic.kernel.spi.TheoryContext

/**
 * Result of first-order pattern-matching rewrite discovery.
 * Also usable by UIs (including the legacy web app) to auto-fill Substitution + Leibniz inputs.
 */
data class RewriteMatch(
    val substitution: Sust,
    val leibnizContext: Bracket?,
    val rewrittenExpr: Term,
    val stepProof: Term
)

/**
 * First-order pattern-matching rewrite engine that synthesizes kernel-verified
 * `TypedI` + `TypedL` + `TypedS` derivation steps automatically (Lean-style `rw` and `simp`).
 */
object RewriteEngine {

    /**
     * Extracts outer abstracted variables from an equality theorem's type `= (\lambda v1..vk. R) (\lambda v1..vk. L)`.
     */
    fun outerVariables(axiomProof: Term): List<Var> {
        val vars = mutableListOf<Var>()
        var cur: Term = (axiomProof.type() as App).q
        while (cur is Bracket) {
            vars.add(cur.x)
            cur = cur.t
        }
        return vars
    }

    /**
     * Matches `pattern` against `target` binding only variables in `patternVarIndices`.
     * Returns a consistent map `varIndex -> Term`, or `null` if no match exists.
     */
    fun matchTerm(
        pattern: Term,
        target: Term,
        patternVarIndices: Set<Int>,
        bindings: MutableMap<Int, Term> = LinkedHashMap()
    ): Map<Int, Term>? {
        return when (pattern) {
            is Var -> {
                if (pattern.indice in patternVarIndices) {
                    val existing = bindings[pattern.indice]
                    if (existing == null) {
                        bindings[pattern.indice] = target
                        bindings
                    } else if (existing.traducBD() == target.traducBD()) {
                        bindings
                    } else {
                        null
                    }
                } else {
                    if (target is Var && target.indice == pattern.indice) bindings else null
                }
            }
            is Const -> {
                if (target is Const && target.id == pattern.id) bindings else null
            }
            is App -> {
                if (target !is App) return null
                matchTerm(pattern.p, target.p, patternVarIndices, bindings) ?: return null
                matchTerm(pattern.q, target.q, patternVarIndices, bindings)
            }
            is Bracket -> {
                if (target !is Bracket || target.x.indice != pattern.x.indice) return null
                val innerVars = patternVarIndices - pattern.x.indice
                matchTerm(pattern.t, target.t, innerVars, bindings)
            }
            else -> if (pattern.traducBD() == target.traducBD()) bindings else null
        }
    }

    private data class SubtermHit(
        val bindings: Map<Int, Term>,
        val contextBody: Term
    )

    private fun findFirstHit(
        target: Term,
        pattern: Term,
        patternVarIndices: Set<Int>,
        holeVar: Var
    ): SubtermHit? {
        // 1. Try matching at root of `target`
        val rootBindings = matchTerm(pattern, target, patternVarIndices)
        if (rootBindings != null) {
            return SubtermHit(rootBindings, holeVar)
        }
        // 2. Recurse into App children (left-to-right in user order: q then p)
        if (target is App) {
            val hitQ = findFirstHit(target.q, pattern, patternVarIndices, holeVar)
            if (hitQ != null) {
                return SubtermHit(hitQ.bindings, App(target.p, hitQ.contextBody))
            }
            val hitP = findFirstHit(target.p, pattern, patternVarIndices, holeVar)
            if (hitP != null) {
                return SubtermHit(hitP.bindings, App(hitP.contextBody, target.q))
            }
        }
        return null
    }

    /** Picks a Leibniz hole variable that does NOT occur free in [term], preventing variable capture. */
    private fun freshHoleVar(term: Term): Var {
        val candidates = listOf(122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112) +
            (97..111).toList() + (65..90).toList() + (123..200).toList()
        for (idx in candidates) {
            val v = Var(idx)
            if (!term.occur(v)) return v
        }
        return Var(999)
    }

    /**
     * Attempts to rewrite a subexpression of `targetExpr` using `ruleProof : [L = R]`
     * (or `[R = L]` when `reverse == true`), returning a kernel-verified step `[targetExpr = rewrittenExpr]`.
     */
    fun findRewrite(
        targetExpr: Term,
        ruleProof: Term,
        reverse: Boolean = false,
        user: String = "lcf",
        ctx: TheoryContext
    ): RewriteMatch? {
        return KernelContextHolder.withContext(ctx) {
            val ruleType = ruleProof.type() as? App ?: return@withContext null
            val eqP = ruleType.p as? App ?: return@withContext null
            val eqConst = eqP.p as? Const ?: return@withContext null
            if (eqConst.id != 0) return@withContext null

            val lhs = ruleType.q.body()
            val rhs = eqP.q.body()
            if (rhs.containT()) return@withContext null

            val pattern = if (reverse) rhs else lhs
            val vars = outerVariables(ruleProof)
            val varIndices = vars.map { it.indice }.toSet()

            val holeVar = freshHoleVar(targetExpr)
            val hit = findFirstHit(targetExpr, pattern, varIndices, holeVar) ?: return@withContext null

            // All pattern variables must be bound (if a variable only occurs on the RHS, keep it unchanged)
            val substVars = ArrayList<Var>(vars.size)
            val substTerms = ArrayList<Term>(vars.size)
            for (v in vars) {
                substVars.add(v)
                val bound = hit.bindings[v.indice] ?: v
                // Parse via CombUtilities when needed so Const.type_ is populated
                val parsed = CombUtilities.getTerm(bound.toString(), user, ctx.symbols) ?: bound
                substTerms.add(parsed)
            }
            val sust = Sust(substVars, substTerms)

            try {
                // Build instantiated equality [pattern[sigma] = replacement[sigma]]
                val instantiated: Term = if (substVars.isEmpty()) {
                    ruleProof
                } else {
                    val varsCsv = substVars.joinToString(",") { "x_{${it.indice}}" }
                    val termsCsv = substTerms.joinToString(",") { t -> if (t is App) "($t)" else t.toString() }
                    val typedI = CombUtilities.getTerm("I^{[$varsCsv := $termsCsv]}", user, ctx.symbols) ?: TypedI(sust)
                    TypedApp(typedI, ruleProof)
                }
                val oriented: Term = if (reverse) {
                    TypedApp(TypedS(), instantiated)
                } else {
                    instantiated
                }

                val isTrivialContext = (hit.contextBody is Var && hit.contextBody.indice == holeVar.indice)
                val leibniz: Bracket?
                val stepProof: Term
                if (isTrivialContext) {
                    leibniz = null
                    stepProof = oriented
                } else {
                    val leibStr = "L^{\\lambda x_{${holeVar.indice}}. ${hit.contextBody}}"
                    val leibTerm = CombUtilities.getTerm(leibStr, user, ctx.symbols)
                        ?: TypedL(Bracket(holeVar, hit.contextBody))
                    leibniz = Bracket(holeVar, hit.contextBody)
                    stepProof = TypedApp(leibTerm, oriented)
                }

                val stepType = stepProof.type() as App
                val actualLhs = stepType.q.body()
                if (actualLhs != targetExpr) {
                    return@withContext null
                }
                val rewritten = (stepType.p as App).q.body()
                RewriteMatch(sust, leibniz, rewritten, stepProof)
            } catch (_: Exception) {
                null
            }
        }
    }

    /**
     * LCF tactic `rw(ruleProof, reverse)`:
     * Rewrites the LHS of an equality goal `[A = B]` (producing subgoal `[A' = B]`)
     * or the body of a truth-judgment goal `[P = T]` (producing subgoal `[P' = T]`),
     * assembling a kernel-verified proof via transitivity/equanimity.
     */
    fun rw(ruleProof: Term, reverse: Boolean = false, user: String = "lcf"): Tactic<Term> = Tactic { goal, ctx ->
        KernelContextHolder.withContext(ctx) {
            val rawGoal = CombUtilities.getTerm(goal.targetStatement, user, ctx.symbols)
                ?: return@withContext TacticResult.Failure("Cannot parse goal statement", goal.targetStatement)
            val goalTerm = if (rawGoal.nPhi() > 0) TypedA(rawGoal, user).type() else rawGoal
            val goalApp = goalTerm as? App
                ?: return@withContext TacticResult.Failure("Goal is not an equality", goal.targetStatement)
            val goalRhs = (goalApp.p as App).q.body()
            val goalLhs = goalApp.q.body()

            val match = findRewrite(goalLhs, ruleProof, reverse, user, ctx)
                ?: return@withContext TacticResult.Failure(
                    "rw failed: rule did not match any subterm of goal LHS",
                    "goalLhs=$goalLhs, rule=${ruleProof.type()}, reverse=$reverse"
                )

            val isTruth = goalRhs.containT()
            val newGoalRaw = if (isTruth) {
                App(App(Const(0, "=", "x0->x0->p"), Const(-1, "T", "p")), match.rewrittenExpr)
            } else {
                App(App(Const(0, "=", "x0->x0->p"), goalRhs), match.rewrittenExpr)
            }

            // If rewriting made LHS == RHS, we can close immediately with stepProof!
            if (!isTruth && match.rewrittenExpr.traducBD() == goalRhs.traducBD()) {
                return@withContext TacticResult.Success(
                    subgoals = emptyList(),
                    validate = { match.stepProof }
                )
            }

            val subgoal = goal.copy(targetStatement = newGoalRaw.toString())
            TacticResult.Success(
                subgoals = listOf(subgoal),
                validate = { subProofs ->
                    val sub = subProofs.single()
                    KernelContextHolder.withContext(ctx) {
                        if (isTruth) {
                            // stepProof : [P = P'], sub : [P' = T]
                            // S(stepProof) : [P' = P]; TypedApp(S(stepProof), sub) : [P = T] via equanimity!
                            TypedApp(TypedApp(TypedS(), match.stepProof), sub)
                        } else {
                            // stepProof : [A = A'], sub : [A' = B] -> TypedApp(stepProof, sub) : [A = B]
                            TypedApp(match.stepProof, sub)
                        }
                    }
                }
            )
        }
    }

    /**
     * LCF tactic `rw(theoremNumber, reverse)`: looks up theorem by number in `TheoryContext` and applies `rw`.
     */
    fun rw(theoremNumber: String, reverse: Boolean = false, user: String = "lcf"): Tactic<Term> = Tactic { goal, ctx ->
        KernelContextHolder.withContext(ctx) {
            val ref = ctx.theorems.findByNumber(theoremNumber, goal.theoryId)
                ?: return@withContext TacticResult.Failure("Rewrite theorem '$theoremNumber' not found in theory ${goal.theoryId}")
            val ruleTerm = CombUtilities.getTerm("A^{${ref.combinatorStatement}}", user, ctx.symbols)
                ?: return@withContext TacticResult.Failure("Cannot construct TypedA for '$theoremNumber'")
            rw(ruleTerm, reverse, user).apply(goal, ctx)
        }
    }

    /**
     * LCF tactic `simp(rules, maxSteps)`: repeatedly applies the first matching rewrite rule
     * from `rules` until no rule matches or `maxSteps` is reached.
     */
    fun simp(rules: List<Term>, maxSteps: Int = 16, user: String = "lcf"): Tactic<Term> {
        val anyRule = Tactic<Term> { goal, ctx ->
            for (rule in rules) {
                val res = rw(rule, reverse = false, user = user).apply(goal, ctx)
                if (res is TacticResult.Success) {
                    return@Tactic res
                }
            }
            TacticResult.Failure("No simp rule matched goal", goal.targetStatement)
        }
        return Tactics.repeat(anyRule, maxDepth = maxSteps)
    }
}
