package org.calclogic.kernel.spi

import org.calclogic.kernel.diagnostics.KernelError
import org.calclogic.kernel.lambdacalculo.TypeVerificationException

/**
 * Pure domain definition of a mathematical or logical symbol (operator or constant).
 * Replaces legacy Hibernate entity `com.calclogic.entity.Simbolo` inside the kernel.
 */
data class SymbolDef @JvmOverloads constructor(
    val id: Int,
    val type: String,
    val latexNotation: String = "",
    val arguments: Int = 0,
    val isInfix: Boolean = false,
    val associativity: Int = 0,
    val precedence: Int = 0,
    val notationTemplate: String = "%(op)",
    val theoryId: Int = 1
) {
    fun isQuantifier(): Boolean = notationTemplate.contains("v")

    companion object {
        @JvmStatic
        @Throws(TypeVerificationException::class)
        fun splitTipo(tipo: String): Array<String> {
            val tipos = ArrayList<String>()
            var parOpen = 0
            var expBegin = 0
            var expEnd = 0
            for (i in tipo.indices) {
                val c = tipo[i]
                if (c == '(') {
                    parOpen++
                } else if (c == ')') {
                    parOpen--
                }
                if (parOpen < 0) {
                    throw TypeVerificationException(KernelError.MalformedTypeSignature(tipo, "unmatched closing parenthesis"))
                }
                if (parOpen == 0 && c == '-' && i + 1 < tipo.length && tipo[i + 1] == '>') {
                    expEnd = i
                    var sub = tipo.substring(expBegin, expEnd).trim()
                    if (sub.startsWith("(") && sub.endsWith(")")) {
                        sub = sub.substring(1, sub.length - 1).trim()
                    }
                    tipos.add(sub)
                    expBegin = i + 2
                }
            }
            if (parOpen != 0) {
                throw TypeVerificationException(KernelError.MalformedTypeSignature(tipo, "unclosed parenthesis"))
            }
            var last = tipo.substring(expBegin).trim()
            if (last.startsWith("(") && last.endsWith(")")) {
                last = last.substring(1, last.length - 1).trim()
            }
            tipos.add(last)
            return tipos.toTypedArray()
        }

        @JvmStatic
        fun joinTipo(tipos: Array<String>): String {
            var tipo = ""
            for (raw in tipos) {
                val t = if (raw.contains("->")) "($raw)" else raw
                tipo = if (tipo.isEmpty()) t else "$tipo->$t"
            }
            return tipo
        }

        private fun isTypeVar(s: String): Boolean =
            s.length >= 2 && s[0] == 'x' && s.substring(1).all { it.isDigit() }

        /**
         * Substitutes bound polymorphic type variables (e.g. `x0 -> Scalar`) inside a type signature.
         */
        @JvmStatic
        fun substituteTypeVars(tipo: String, bindings: Map<String, String>): String {
            if (bindings.isEmpty()) return tipo
            if (!tipo.contains("->")) {
                return bindings[tipo] ?: tipo
            }
            val parts = splitTipo(tipo)
            val replaced = parts.map { substituteTypeVars(it, bindings) }.toTypedArray()
            return joinTipo(replaced)
        }

        /**
         * Records bindings for polymorphic type variables (`x0`, `x1`, ...) by unifying [pattern] with [actual].
         * Concrete sorts (`Scalar`, `Vec`, `p`, `t`, ...) are never bound; `*` does not bind a concrete sort.
         */
        @JvmStatic
        fun bindTypeVars(pattern: String, actual: String, bindings: MutableMap<String, String>) {
            if (actual == "*" || isTypeVar(actual)) return
            if (isTypeVar(pattern)) {
                bindings.putIfAbsent(pattern, actual)
                return
            }
            if (pattern.contains("->") && actual.contains("->")) {
                val pParts = splitTipo(pattern)
                val aParts = splitTipo(actual)
                if (pParts.size == aParts.size) {
                    for (i in pParts.indices) {
                        bindTypeVars(pParts[i], aParts[i], bindings)
                    }
                }
            }
        }

        @JvmStatic
        @Throws(TypeVerificationException::class)
        fun matchTipo(tipo1: String, tipo2: String): String =
            matchTipoWithBindings(tipo1.trim(), tipo2.trim(), LinkedHashMap())

        @JvmStatic
        @Throws(TypeVerificationException::class)
        fun matchTipo(tipo1: Array<String>, tipo2: Array<String>): String =
            matchTipoArrayWithBindings(tipo1, tipo2, LinkedHashMap())

        @Throws(TypeVerificationException::class)
        private fun matchTipoWithBindings(
            raw1: String,
            raw2: String,
            bindings: MutableMap<String, String>
        ): String {
            val tipo1 = substituteTypeVars(raw1.trim(), bindings)
            val tipo2 = substituteTypeVars(raw2.trim(), bindings)
            if (tipo1 == "*") return tipo2
            if (tipo2 == "*") return tipo1
            if (tipo1 == tipo2) return tipo1
            if (isTypeVar(tipo1)) {
                if (!isTypeVar(tipo2)) bindings[tipo1] = tipo2
                return tipo2
            }
            if (isTypeVar(tipo2)) {
                bindings[tipo2] = tipo1
                return tipo1
            }
            val isAtom1 = !tipo1.contains("->")
            val isAtom2 = !tipo2.contains("->")
            if (isAtom1 && isAtom2 && tipo1 != tipo2) {
                throw TypeVerificationException(KernelError.TypeMismatch(tipo2, tipo1))
            }
            val t1 = splitTipo(tipo1)
            val t2 = splitTipo(tipo2)
            return matchTipoArrayWithBindings(t1, t2, bindings)
        }

        @Throws(TypeVerificationException::class)
        private fun matchTipoArrayWithBindings(
            tipo1: Array<String>,
            tipo2: Array<String>,
            bindings: MutableMap<String, String>
        ): String {
            if (tipo1.size != tipo2.size) {
                throw TypeVerificationException(KernelError.TypeMismatch(joinTipo(tipo2), joinTipo(tipo1)))
            }
            val tipos = ArrayList<String>(tipo1.size)
            for (i in tipo1.indices) {
                tipos.add(matchTipoWithBindings(tipo1[i], tipo2[i], bindings))
            }
            return joinTipo(tipos.map { substituteTypeVars(it, bindings) }.toTypedArray())
        }
    }
}

/**
 * Read-only port providing symbol metadata to the kernel (parsing, type checking,
 * LaTeX formatting, and operator properties).
 */
interface SymbolRegistry {
    fun getSymbol(id: Int): SymbolDef?
    fun getAllSymbols(): List<SymbolDef>
    fun getSymbolsByTheory(theoryId: Int): List<SymbolDef>

    /** Returns true if symbol `id` is a symmetric, associative binary operator with an identity element. */
    fun isSymmetAssociaBinaOpWithIdentity(id: Int): Boolean = false

    /** Returns true if symbol `identityId` is the identity element of binary operator `opId`. */
    fun isIdentityOfOp(identityId: Int, opId: Int): Boolean = false

    /** Returns all transitive relational operators available in the current scope. */
    fun getAllTransitiveOps(): List<SymbolDef> = emptyList()

    /** Returns the transitivity theorem combinator for `opId`, or `""` if not transitive. */
    fun isTransitiveOp(opId: Int): String = ""

    /** Returns the symmetric dual of a transitive operator (e.g., `<` <-> `>`), if any. */
    fun getSymmetricOp(opId: Int): SymbolDef? = null

    /** Symbol ID for propositional function application (default: 10). */
    fun getPropFunApp(): Int = CoreLogicSymbols.APP_DOT

    /** Symbol ID for term function application (default: 10). */
    fun getTermFunApp(): Int = CoreLogicSymbols.APP_DOT

    /** Symbol ID for the variable binary operator star (default: 13). */
    fun getVarBinaryOpId(): Int = CoreLogicSymbols.STAR_OP

    /** Symbol definition for the variable binary operator star. */
    fun getVarBinaryOp(): SymbolDef? = getSymbol(getVarBinaryOpId())

    /** String notation for propositional function application. */
    fun propFunAppSym(): String = " "

    /** String notation for term function application. */
    fun termFunAppSym(): String = " "

    /**
     * Returns symmetry metadata code for a binary operator (legacy `SimboloManager.isSymetric` protocol):
     * `"n"` if not symmetric, `"sc_{id}"` or `"yc_{id}"` if symmetric with operator `id`.
     */
    fun isSymetric(opId: Int): String = "n"
}
