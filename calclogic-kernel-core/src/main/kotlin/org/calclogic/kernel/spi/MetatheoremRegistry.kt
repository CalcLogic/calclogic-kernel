package org.calclogic.kernel.spi

/**
 * Read-only port providing metatheorem lookup (replaces legacy `Dispone` / `DisponeManager`).
 */
interface MetatheoremRegistry {
    fun findByCombinator(combinatorStatement: String): TheoremRef? = null
    fun findByNumber(number: String): TheoremRef? = null

    companion object {
        @JvmField
        val EMPTY: MetatheoremRegistry = object : MetatheoremRegistry {}
    }
}
