package org.calclogic.kernel.spi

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
)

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

    /** Returns the symmetric dual of a transitive operator (e.g., `<` <-> `>`), if any. */
    fun getSymmetricOp(opId: Int): SymbolDef? = null
}
