package org.calclogic.kernel.spi

/**
 * Pure domain reference to a theorem or axiom in a theory library.
 * Replaces legacy `Teorema` + `Resuelve` entities inside the kernel.
 */
data class TheoremRef @JvmOverloads constructor(
    val number: String,
    val combinatorStatement: String,
    val name: String = "",
    val variables: String = "",
    val theoryId: Int = 1,
    val isAxiom: Boolean = false,
    val isProved: Boolean = true,
    val pureCombinator: String? = null,
    val constList: List<Int> = emptyList()
)

/**
 * Read-only port providing theorem lookup and pure-combinator analogy indexing to the kernel.
 */
interface TheoremRegistry {
    fun findByCombinator(combinatorStatement: String, theoryId: Int? = null): TheoremRef?
    fun findByNumber(number: String, theoryId: Int? = null): TheoremRef?
    fun findById(id: Int): TheoremRef? = null
    fun findAllProved(theoryId: Int? = null): List<TheoremRef>
    fun findByPureCombinator(pureCombinator: String, theoryId: Int? = null): List<TheoremRef>

    /** Returns reflexivity metatheorem kind for `operatorStr` (legacy `isReflexiveOperatorForUser`). */
    fun isReflexiveOperator(operatorStr: String): Int = 0
}
