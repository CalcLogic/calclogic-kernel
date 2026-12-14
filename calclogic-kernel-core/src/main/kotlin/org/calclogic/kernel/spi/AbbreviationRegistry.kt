package org.calclogic.kernel.spi

/**
 * Pure domain definition of a user-defined abbreviation / predicate alias.
 * Replaces legacy `Predicado` + `Dispone` entities inside the kernel.
 */
data class AbbreviationDef @JvmOverloads constructor(
    val alias: String,
    val arguments: Int,
    val combinatorBody: String,
    val notationTemplate: String = "",
    val variables: String = ""
)

/**
 * Read-only port providing abbreviation / alias definitions to the kernel parser and LaTeX formatter.
 */
interface AbbreviationRegistry {
    fun findByAlias(alias: String): AbbreviationDef?
    fun findAll(): List<AbbreviationDef>
}
