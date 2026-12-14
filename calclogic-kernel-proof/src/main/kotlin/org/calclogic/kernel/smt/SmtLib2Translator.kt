package org.calclogic.kernel.smt

import org.calclogic.kernel.lambdacalculo.App
import org.calclogic.kernel.lambdacalculo.Const
import org.calclogic.kernel.lambdacalculo.Term
import org.calclogic.kernel.lambdacalculo.Var
import org.calclogic.kernel.spi.SymbolRegistry

/**
 * Translates CalcLogic [Term]s (propositional logic, equality, arithmetic, and
 * uninterpreted functions) into standard SMT-LIB2 scripts for Z3 / cvc5.
 */
object SmtLib2Translator {

    data class Translation(
        val script: String,
        val declaredVars: Map<String, String>
    )

    private fun varName(v: Var): String =
        if (v.indice in 65..122 && Character.isLetter(v.indice.toChar())) {
            "${v.indice.toChar()}_${v.indice}"
        } else {
            "v_${v.indice}"
        }

    /**
     * Builds an SMT-LIB2 refutation query: asserts `hypotheses` and `(not goal)`,
     * then runs `(check-sat)` and `(get-model)`.
     * - `unsat` => `goal` is valid under `hypotheses`
     * - `sat`   => concrete counterexample model!
     */
    fun buildRefutationScript(
        goal: Term,
        hypotheses: List<Term> = emptyList(),
        symbols: SymbolRegistry,
        useIntArithmetic: Boolean = false
    ): Translation {
        val termSort = if (useIntArithmetic) "Int" else "U"
        val varSorts = LinkedHashMap<String, String>()
        val ufDecls = LinkedHashMap<String, Pair<List<String>, String>>()

        fun inferSort(expr: Term, expected: String = "Bool"): String = when (expr) {
            is Var -> {
                val name = varName(expr)
                varSorts.putIfAbsent(name, expected)
                varSorts[name]!!
            }
            is Const -> when (expr.id) {
                8, 9, -1 -> "Bool"
                89, 90 -> termSort
                else -> {
                    val sym = symbols.getSymbol(expr.id)
                    if (sym?.type == "p") "Bool" else termSort
                }
            }
            is App -> {
                val head = uncurryHead(expr)
                if (head is Const) {
                    when (head.id) {
                        0, 1, 2, 3, 4, 5, 6, 7, 12, 15, 65, 66, 67, 68, 2002, 2003 -> "Bool"
                        else -> {
                            val sym = symbols.getSymbol(head.id)
                            if (sym != null && sym.type.endsWith("->p")) "Bool" else termSort
                        }
                    }
                } else expected
            }
            else -> expected
        }

        fun translateExpr(expr: Term, expectedSort: String, allowTopLevelBracket: Boolean = false): String {
            // Only unwrap top-level universal Bracket abstractions on equation sides;
            // nested lambdas / quantifier binders must not be silently stripped.
            val body = if (allowTopLevelBracket) expr.body() else expr
            return when (body) {
                is Var -> {
                    val name = varName(body)
                    varSorts.putIfAbsent(name, expectedSort)
                    name
                }
                is Const -> when (body.id) {
                    8, -1 -> "true"
                    9 -> "false"
                    89 -> if (useIntArithmetic) "0" else {
                        ufDecls.putIfAbsent("c_89", emptyList<String>() to termSort); "c_89"
                    }
                    90 -> if (useIntArithmetic) "1" else {
                        ufDecls.putIfAbsent("c_90", emptyList<String>() to termSort); "c_90"
                    }
                    else -> {
                        val symName = "c_${body.id}"
                        ufDecls.putIfAbsent(symName, emptyList<String>() to expectedSort)
                        symName
                    }
                }
                is App -> {
                    val args = ArrayList<Term>()
                    var cur: Term = body
                    while (cur is App) {
                        args.add(cur.q)
                        cur = cur.p
                    }
                    // Note: CalcLogic curries binary ops as ((c_op arg2) arg1), so args = [arg1, arg2]!
                    if (cur is Const) {
                        when (cur.id) {
                            0 -> { // Meta equality: [P = T] means P; [A = B] means (= A B)
                                val lhs = args[0]
                                val rhs = args[1]
                                if (rhs.containT()) {
                                    translateExpr(lhs, "Bool", allowTopLevelBracket = true)
                                } else if (lhs.containT()) {
                                    translateExpr(rhs, "Bool", allowTopLevelBracket = true)
                                } else {
                                    val s = inferSort(lhs, inferSort(rhs, termSort))
                                    "(= ${translateExpr(lhs, s, allowTopLevelBracket = true)} ${translateExpr(rhs, s, allowTopLevelBracket = true)})"
                                }
                            }
                            62 -> throw IllegalArgumentException(
                                "Quantifiers (c_{62}) are not supported in quantifier-free SMT-LIB2 translation"
                            )
                            1 -> "(= ${translateExpr(args[0], "Bool")} ${translateExpr(args[1], "Bool")})"
                            2 -> "(=> ${translateExpr(args[0], "Bool")} ${translateExpr(args[1], "Bool")})"
                            3 -> "(=> ${translateExpr(args[1], "Bool")} ${translateExpr(args[0], "Bool")})"
                            4 -> "(or ${translateExpr(args[0], "Bool")} ${translateExpr(args[1], "Bool")})"
                            5 -> "(and ${translateExpr(args[0], "Bool")} ${translateExpr(args[1], "Bool")})"
                            6 -> "(distinct ${translateExpr(args[0], "Bool")} ${translateExpr(args[1], "Bool")})"
                            7 -> "(not ${translateExpr(args[0], "Bool")})"
                            12 -> "(distinct ${translateExpr(args[0], termSort)} ${translateExpr(args[1], termSort)})"
                            15 -> "(= ${translateExpr(args[0], termSort)} ${translateExpr(args[1], termSort)})"
                            86 -> if (useIntArithmetic) "(+ ${translateExpr(args[0], "Int")} ${translateExpr(args[1], "Int")})"
                                  else ufCall(cur.id, args, termSort, ufDecls, ::translateExpr)
                            88 -> if (useIntArithmetic) "(* ${translateExpr(args[0], "Int")} ${translateExpr(args[1], "Int")})"
                                  else ufCall(cur.id, args, termSort, ufDecls, ::translateExpr)
                            91 -> if (useIntArithmetic) "(- ${translateExpr(args[0], "Int")})"
                                  else ufCall(cur.id, args, termSort, ufDecls, ::translateExpr)
                            92 -> if (useIntArithmetic) "(- ${translateExpr(args[0], "Int")} ${translateExpr(args[1], "Int")})"
                                  else ufCall(cur.id, args, termSort, ufDecls, ::translateExpr)
                            65, 2003 -> if (useIntArithmetic) "(< ${translateExpr(args[0], "Int")} ${translateExpr(args[1], "Int")})"
                                        else ufCall(cur.id, args, "Bool", ufDecls, ::translateExpr)
                            66, 2002 -> if (useIntArithmetic) "(<= ${translateExpr(args[0], "Int")} ${translateExpr(args[1], "Int")})"
                                        else ufCall(cur.id, args, "Bool", ufDecls, ::translateExpr)
                            67 -> if (useIntArithmetic) "(> ${translateExpr(args[0], "Int")} ${translateExpr(args[1], "Int")})"
                                  else ufCall(cur.id, args, "Bool", ufDecls, ::translateExpr)
                            68 -> if (useIntArithmetic) "(>= ${translateExpr(args[0], "Int")} ${translateExpr(args[1], "Int")})"
                                  else ufCall(cur.id, args, "Bool", ufDecls, ::translateExpr)
                            else -> ufCall(cur.id, args, expectedSort, ufDecls, ::translateExpr, termSort)
                        }
                    } else {
                        throw IllegalArgumentException("Unsupported application head for SMT-LIB2 translation: $cur")
                    }
                }
                else -> throw IllegalArgumentException("Unsupported term node for SMT-LIB2 translation: ${body.javaClass.simpleName}")
            }
        }

        val hypSmt = hypotheses.map { translateExpr(it, "Bool", allowTopLevelBracket = true) }
        val goalSmt = translateExpr(goal, "Bool", allowTopLevelBracket = true)

        val sb = StringBuilder()
        sb.appendLine("(set-logic ALL)")
        if (!useIntArithmetic) {
            sb.appendLine("(declare-sort U 0)")
        }
        for ((fn, sig) in ufDecls) {
            sb.appendLine("(declare-fun $fn (${sig.first.joinToString(" ")}) ${sig.second})")
        }
        for ((v, sort) in varSorts) {
            sb.appendLine("(declare-const $v $sort)")
        }
        for (h in hypSmt) {
            sb.appendLine("(assert $h)")
        }
        sb.appendLine("(assert (not $goalSmt))")
        sb.appendLine("(check-sat)")
        sb.appendLine("(get-model)")
        return Translation(sb.toString(), varSorts)
    }

    private fun ufCall(
        id: Int,
        args: List<Term>,
        retSort: String,
        ufDecls: MutableMap<String, Pair<List<String>, String>>,
        translate: (Term, String) -> String,
        argSort: String = "U"
    ): String {
        val fn = "c_$id"
        val argSorts = List(args.size) { argSort }
        ufDecls.putIfAbsent(fn, argSorts to retSort)
        val translatedArgs = args.map { translate(it, argSort) }
        return if (translatedArgs.isEmpty()) fn else "($fn ${translatedArgs.joinToString(" ")})"
    }

    private fun uncurryHead(term: Term): Term {
        var cur = term
        while (cur is App) cur = cur.p
        return cur
    }
}
