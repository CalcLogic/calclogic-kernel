package org.calclogic.kernel.spi

import org.junit.jupiter.api.Assertions.assertEquals
import org.junit.jupiter.api.Assertions.assertNotNull
import org.junit.jupiter.api.Assertions.assertNull
import org.junit.jupiter.api.Assertions.assertTrue
import org.junit.jupiter.api.Test

class InMemoryTheoryContextTest {

    @Test
    fun `core symbols and propositional library are preloaded by default`() {
        val ctx = InMemoryTheoryContext()

        assertNotNull(ctx.symbols.getSymbol(CoreLogicSymbols.IMP))
        assertNotNull(ctx.symbols.getSymbol(CoreLogicSymbols.QUANTIFIER))
        assertTrue(CoreLogicSymbols.isCoreSymbolId(CoreLogicSymbols.TERM_EQ))
        assertNotNull(ctx.theorems.findByCombinator(CorePropositionalLibrary.AX_REFL_IMP))
        assertNotNull(ctx.theorems.findByNumber("3.85.a"))
    }

    @Test
    fun `theory visibility respects transitive inclusion hierarchy`() {
        val ctx = InMemoryTheoryContext()
        // 1 (Predicate Logic) -> 2 (Groups) -> 3 (Rings) -> 4 (Fields)
        ctx.addTheoryInclusion(1, 2)
            .addTheoryInclusion(2, 3)
            .addTheoryInclusion(3, 4)

        val addSym = SymbolDef(id = 55, type = "t->t->t", latexNotation = "+", theoryId = 2)
        val mulSym = SymbolDef(id = 57, type = "t->t->t", latexNotation = "*", theoryId = 3)
        ctx.registerSymbol(addSym).registerSymbol(mulSym)

        val groupComm = TheoremRef(
            number = "G.1",
            combinatorStatement = "= (\\Phi_{bb} \\Phi_{b} c_{55}) (\\Phi_{cb} c_{55} \\Phi_{cb})",
            theoryId = 2,
            pureCombinator = "PURE_COMM",
            constList = listOf(55)
        )
        val ringMulComm = TheoremRef(
            number = "R.1",
            combinatorStatement = "= (\\Phi_{bb} \\Phi_{b} c_{57}) (\\Phi_{cb} c_{57} \\Phi_{cb})",
            theoryId = 3,
            pureCombinator = "PURE_COMM",
            constList = listOf(57)
        )
        ctx.registerTheorem(groupComm).registerTheorem(ringMulComm)

        // From Groups (2): sees '+' and G.1, does NOT see '*' or R.1
        assertTrue(ctx.symbols.getSymbolsByTheory(2).any { it.id == 55 })
        assertTrue(ctx.symbols.getSymbolsByTheory(2).none { it.id == 57 })
        assertNotNull(ctx.theorems.findByNumber("G.1", theoryId = 2))
        assertNull(ctx.theorems.findByNumber("R.1", theoryId = 2))

        // From Fields (4): transitively sees both Groups (2) and Rings (3)
        assertTrue(ctx.symbols.getSymbolsByTheory(4).any { it.id == 55 })
        assertTrue(ctx.symbols.getSymbolsByTheory(4).any { it.id == 57 })
        assertEquals(2, ctx.theorems.findByPureCombinator("PURE_COMM", theoryId = 4).size)
    }
}
