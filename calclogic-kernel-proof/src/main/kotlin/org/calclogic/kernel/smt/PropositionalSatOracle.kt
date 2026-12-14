package org.calclogic.kernel.smt

import org.calclogic.kernel.lambdacalculo.App
import org.calclogic.kernel.lambdacalculo.Bracket
import org.calclogic.kernel.lambdacalculo.Const
import org.calclogic.kernel.lambdacalculo.Term
import org.calclogic.kernel.lambdacalculo.Var
import org.calclogic.kernel.spi.SymbolRegistry

/**
 * Zero-dependency built-in propositional counterexample oracle for CalcLogic.
 * Evaluates pure propositional formulas over all truth assignments (up to `maxVars`, default 12)
 * in sub-millisecond time without requiring Z3 or native binaries.
 */
class PropositionalSatOracle(private val maxVars: Int = 12) : SmtOracle {

    override fun checkValidity(
        goal: Term,
        hypotheses: List<Term>,
        symbols: SymbolRegistry
    ): SmtResult {
        val start = System.currentTimeMillis()
        val vars = LinkedHashSet<Int>()
        try {
            hypotheses.forEach { collectVars(it.body(), vars) }
            collectVars(goal.body(), vars)
        } catch (e: IllegalArgumentException) {
            return SmtResult.Unknown(e.message ?: "Non-propositional term", "builtin-prop-sat")
        }

        if (vars.size > maxVars) {
            return SmtResult.Unknown("Too many propositional variables (${vars.size} > $maxVars)", "builtin-prop-sat")
        }

        val varList = vars.toList()
        val total = 1 shl varList.size
        val env = HashMap<Int, Boolean>(varList.size)

        for (mask in 0 until total) {
            for (i in varList.indices) {
                env[varList[i]] = ((mask shr i) and 1) == 1
            }
            val hypsHold = hypotheses.all { evalProp(it.body(), env) }
            if (hypsHold && !evalProp(goal.body(), env)) {
                val model = LinkedHashMap<String, String>()
                for (v in varList) {
                    val name = if (v in 65..122 && Character.isLetter(v.toChar())) v.toChar().toString() else "x_$v"
                    model[name] = env[v].toString()
                }
                return SmtResult.Counterexample(
                    model = model,
                    rawModel = model.toString(),
                    solverName = "builtin-prop-sat",
                    elapsedMs = System.currentTimeMillis() - start
                )
            }
        }
        return SmtResult.Valid("builtin-prop-sat", System.currentTimeMillis() - start)
    }

    private fun collectVars(t: Term, out: MutableSet<Int>) {
        when (t) {
            is Var -> out.add(t.indice)
            is Const -> {
                if (t.id !in setOf(-1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9)) {
                    throw IllegalArgumentException("Non-propositional constant c_{${t.id}}")
                }
            }
            is App -> {
                collectVars(t.p, out)
                collectVars(t.q, out)
            }
            is Bracket -> collectVars(t.body(), out)
            else -> throw IllegalArgumentException("Unsupported node ${t.javaClass.simpleName}")
        }
    }

    private fun evalProp(t: Term, env: Map<Int, Boolean>): Boolean = when (t) {
        is Bracket -> evalProp(t.body(), env)
        is Var -> env[t.indice] ?: false
        is Const -> when (t.id) {
            8, -1 -> true
            9 -> false
            else -> throw IllegalArgumentException("Unexpected constant c_{${t.id}}")
        }
        is App -> {
            val args = ArrayList<Term>()
            var cur: Term = t
            while (cur is App) {
                args.add(cur.q)
                cur = cur.p
            }
            val op = cur as? Const ?: throw IllegalArgumentException("Expected Const head")
            when (op.id) {
                0 -> {
                    if (args[1].containT()) evalProp(args[0], env)
                    else if (args[0].containT()) evalProp(args[1], env)
                    else evalProp(args[0], env) == evalProp(args[1], env)
                }
                1 -> evalProp(args[0], env) == evalProp(args[1], env)
                2 -> !evalProp(args[0], env) || evalProp(args[1], env)
                3 -> !evalProp(args[1], env) || evalProp(args[0], env)
                4 -> evalProp(args[0], env) || evalProp(args[1], env)
                5 -> evalProp(args[0], env) && evalProp(args[1], env)
                6 -> evalProp(args[0], env) != evalProp(args[1], env)
                7 -> !evalProp(args[0], env)
                else -> throw IllegalArgumentException("Unsupported propositional operator c_{${op.id}}")
            }
        }
        else -> throw IllegalArgumentException("Unsupported node ${t.javaClass.simpleName}")
    }
}
