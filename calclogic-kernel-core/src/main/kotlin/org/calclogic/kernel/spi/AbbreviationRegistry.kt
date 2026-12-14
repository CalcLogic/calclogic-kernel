package org.calclogic.kernel.spi

/**
 * Key identifying an abbreviation / predicate alias by name and owner.
 * Replaces legacy Hibernate composite key `com.calclogic.entity.PredicadoId`.
 */
data class AbbreviationKey @JvmOverloads constructor(
    val alias: String = "",
    val owner: String = "admin"
)

/**
 * Pure domain definition of a user-defined abbreviation / predicate alias.
 * Replaces legacy `Predicado` + `Dispone` entities inside the kernel.
 */
data class AbbreviationDef @JvmOverloads constructor(
    val alias: String,
    val arguments: Int,
    val combinatorBody: String,
    val notationTemplate: String = "",
    val variables: String = "",
    val argumentPositions: String = ""
)

/**
 * Read-only port providing abbreviation / alias definitions to the kernel parser and LaTeX formatter.
 */
interface AbbreviationRegistry {
    fun findByAlias(alias: String): AbbreviationDef?
    fun findByKey(key: AbbreviationKey): AbbreviationDef? = findByAlias(key.alias)
    fun findAll(): List<AbbreviationDef>
}
