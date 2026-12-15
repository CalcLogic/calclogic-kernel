package org.calclogic.kernel.tactic

import org.calclogic.kernel.lambdacalculo.App
import org.calclogic.kernel.lambdacalculo.Bracket
import org.calclogic.kernel.lambdacalculo.Const
import org.calclogic.kernel.lambdacalculo.Sust
import org.calclogic.kernel.lambdacalculo.Term
import org.calclogic.kernel.lambdacalculo.TypedA
import org.calclogic.kernel.lambdacalculo.TypedApp
import org.calclogic.kernel.lambdacalculo.TypedI
import org.calclogic.kernel.lambdacalculo.TypedL
import org.calclogic.kernel.lambdacalculo.Var
import org.calclogic.kernel.parse.CombUtilities
import org.calclogic.kernel.spi.KernelContextHolder
import org.calclogic.kernel.spi.TheoryContext

/**
 * LCF `congr` (structural congruence) tactic.
 *
 * Reduces a congruence goal — `[L =_0 R]`, `[(L ≡ R) = T]`, or `[(L =_{15} R) = T]` — into
 * one subgoal per structurally differing leaf, then reassembles a kernel-verified proof
 * bottom-up via Leibniz substitution and transitivity, bridging back to the goal form when
 * necessary. Every produced proof is assembled through the TCB ([TypedApp], [TypedL], ...).
 */
object CongruenceEngine {

    private enum class Form { A, B, C }

    private data class Leaf(val subL: Term, val subR: Term, val path: String)

    fun congr(maxDepth: Int = 8, user: String = "lcf"): Tactic<Term> = Tactic { goal, ctx ->
        KernelContextHolder.withContext(ctx) {
            try {
                val goalTerm = parseGoal(goal.targetStatement, user, ctx)
                    ?: return@withContext TacticResult.Failure("Cannot parse goal statement", goal.targetStatement)

                val form = detectForm(goalTerm)
                    ?: return@withContext TacticResult.Failure(
                        "congr requires an equality goal [L = R], [(L ≡ R) = T], or [(L =_{15} R) = T]",
                        goal.targetStatement
                    )

                val (l, r) = formOperands(goalTerm, form)

                // Identical sides: reuse the reflexivity closer directly.
                if (l.traducBD() == r.traducBD()) {
                    return@withContext Tactics.rfl(user).apply(goal, ctx)
                }

                val leaves = mutableListOf<Leaf>()
                val error = decompose(l, r, 0, maxDepth, "", leaves)
                if (error != null) {
                    return@withContext TacticResult.Failure(error, goal.targetStatement)
                }
                if (leaves.isEmpty()) {
                    return@withContext Tactics.rfl(user).apply(goal, ctx)
                }

                val subgoals = leaves.map { leaf ->
                    val statement = App(App(Const(0, "=", "x0->x0->p"), leaf.subR), leaf.subL)
                        .abstractEq(null)
                        .toString()
                    Goal(statement, goal.localHypotheses, goal.theoryId)
                }

                TacticResult.Success(
                    subgoals = subgoals,
                    validate = { subProofs ->
                        KernelContextHolder.withContext(ctx) {
                            var current = l
                            var acc: Term? = null
                            for (i in leaves.indices) {
                                val leaf = leaves[i]
                                val z = freshHoleVar(current, leaf.subR)
                                val contextBody = replaceAt(current, leaf.path, z)
                                val stepProof = if (contextBody is Var && contextBody.indice == z.indice) {
                                    subProofs[i]
                                } else {
                                    val leibStr = "L^{\\lambda x_{${z.indice}}. $contextBody}"
                                    val leibTerm = CombUtilities.getTerm(leibStr, user, ctx.symbols)
                                        ?: TypedL(Bracket(z, contextBody))
                                    TypedApp(leibTerm, subProofs[i])
                                }
                                acc = if (acc == null) stepProof else TypedApp(acc, stepProof)
                                current = replaceAt(current, leaf.path, leaf.subR)
                            }
                            val metaProof = acc ?: throw IllegalStateException("congr: no proof assembled")
                            bridge(metaProof, form, l, r, user, ctx)
                        }
                    }
                )
            } catch (e: Exception) {
                TacticResult.Failure("congr failed: ${e.message ?: e.javaClass.simpleName}")
            }
        }
    }

    private fun parseGoal(expr: String, user: String, ctx: TheoryContext): Term? {
        val raw = CombUtilities.getTerm(expr, user, ctx.symbols) ?: return null
        return if (raw.nPhi() > 0) TypedA(raw, user).type() else raw
    }

    private fun detectForm(goalTerm: Term): Form? {
        if (goalTerm !is App || goalTerm.p !is App || (goalTerm.p as App).p !is Const ||
            ((goalTerm.p as App).p as Const).id != 0
        ) {
            return null
        }
        val lhs = goalTerm.q.body()
        val rhs = (goalTerm.p as App).q.body()
        if (!rhs.containT()) return Form.A
        val inner = lhs as? App ?: return null
        val op = (inner.p as? App)?.p as? Const ?: return null
        return when (op.id) {
            1 -> Form.B
            15 -> Form.C
            else -> null
        }
    }

    private fun formOperands(goalTerm: Term, form: Form): Pair<Term, Term> {
        val goal = goalTerm as App
        val lhs = goal.q.body()
        val rhs = (goal.p as App).q.body()
        return when (form) {
            Form.A -> lhs to rhs
            Form.B, Form.C -> {
                val inner = lhs as App
                inner.q to (inner.p as App).q
            }
        }
    }

    private fun decompose(
        lhs: Term,
        rhs: Term,
        depth: Int,
        maxDepth: Int,
        path: String,
        out: MutableList<Leaf>
    ): String? {
        if (lhs.traducBD() == rhs.traducBD()) return null
        if (depth >= maxDepth) {
            out.add(Leaf(lhs, rhs, path))
            return null
        }
        if (lhs is App && rhs is App) {
            val (headL, argsL) = unwindSpine(lhs)
            val (headR, argsR) = unwindSpine(rhs)
            if (headL.traducBD() == headR.traducBD() && argsL.size == argsR.size) {
                for (i in argsL.indices) {
                    val childPath = path + "p".repeat(i) + "q"
                    decompose(argsL[i], argsR[i], depth + 1, maxDepth, childPath, out)?.let { return it }
                }
                return null
            }
            if (depth == 0) return "congr: head symbols or arities do not match"
            out.add(Leaf(lhs, rhs, path))
            return null
        }
        // Var, Const, Bracket, or mismatched AST node kinds: keep as atomic leaf.
        if (depth == 0) return "congr: cannot decompose goal"
        out.add(Leaf(lhs, rhs, path))
        return null
    }

    private fun unwindSpine(app: App): Pair<Term, List<Term>> {
        val args = mutableListOf<Term>()
        var cur: Term = app
        while (cur is App) {
            args.add(cur.q)
            cur = cur.p
        }
        return cur to args
    }

    private fun replaceAt(term: Term, path: String, hole: Term): Term {
        if (path.isEmpty()) return hole
        val app = term as App
        return when (path[0]) {
            'p' -> App(replaceAt(app.p, path.substring(1), hole), app.q, false)
            'q' -> App(app.p, replaceAt(app.q, path.substring(1), hole), false)
            else -> throw IllegalStateException("congr: invalid path segment '${path[0]}'")
        }
    }

    private fun freshHoleVar(a: Term, b: Term): Var {
        val candidates = listOf(122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112) +
            (97..111).toList() + (65..90).toList() + (123..200).toList()
        for (idx in candidates) {
            val v = Var(idx)
            if (!a.occur(v) && !b.occur(v)) return v
        }
        return Var(999)
    }

    private fun bridge(metaProof: Term, form: Form, l: Term, r: Term, user: String, ctx: TheoryContext): Term {
        return when (form) {
            Form.A -> metaProof
            Form.B -> {
                val rflLL = reflexivityEquiv(l, user, ctx)
                val z = freshHoleVar(l, r)
                val leibBody = App(App(Const(1, "c_{1}", "p->p->p"), z), l)
                val leibTerm = CombUtilities.getTerm("L^{\\lambda x_{${z.indice}}. $leibBody}", user, ctx.symbols)
                    ?: TypedL(Bracket(z, leibBody))
                val leibnizBridge = TypedApp(leibTerm, metaProof)
                TypedApp(leibnizBridge, rflLL)
            }
            Form.C -> {
                val rflLL = reflexivityTermEq(l, user, ctx)
                val z = freshHoleVar(l, r)
                val leibBody = App(App(Const(15, "c_{15}", "t->t->p"), z), l)
                val leibTerm = CombUtilities.getTerm("L^{\\lambda x_{${z.indice}}. $leibBody}", user, ctx.symbols)
                    ?: TypedL(Bracket(z, leibBody))
                val leibnizBridge = TypedApp(leibTerm, metaProof)
                TypedApp(leibnizBridge, rflLL)
            }
        }
    }

    private fun reflexivityEquiv(l: Term, user: String, ctx: TheoryContext): Term {
        val pEqTrue = CombUtilities.getTerm(
            "I^{[x_{113}:=$l]} A^{= (\\Phi_{(b,)} c_{1}) (\\Phi_{K} c_{8})}",
            user,
            ctx.symbols
        ) ?: throw IllegalStateException("congr: cannot construct equivalence reflexivity")
        val trueEqT = CombUtilities.getTerm("A^{= T c_{8}}", user, ctx.symbols)!!
        return TypedApp(pEqTrue, trueEqT)
    }

    private fun reflexivityTermEq(l: Term, user: String, ctx: TheoryContext): Term {
        val reflAx = CombUtilities.getTerm("A^{= (\\Phi_{K} T) (\\Phi_{(b,)} c_{15})}", user, ctx.symbols)
            ?: throw IllegalStateException("congr: cannot construct term-equality reflexivity")
        val reflType = reflAx.type()
        val boundVar = if (reflType is App && reflType.q is Bracket) (reflType.q as Bracket).x else Var(120)
        val inst = TypedI(Sust(listOf(boundVar), listOf(l)))
        return TypedApp(inst, reflAx)
    }
}
