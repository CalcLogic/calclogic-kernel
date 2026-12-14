package org.calclogic.kernel.spi

import org.calclogic.kernel.theory.TheoryHierarchy

/**
 * Explicit, thread-safe context grouping all ports needed by the CalcLogic kernel.
 * Replaces global mutable static fields (`TypedA.sm_`, `TypedA.rm_`).
 */
interface TheoryContext {
    val symbols: SymbolRegistry
    val theorems: TheoremRegistry
    val abbreviations: AbbreviationRegistry
    val hierarchy: TheoryHierarchy
}
