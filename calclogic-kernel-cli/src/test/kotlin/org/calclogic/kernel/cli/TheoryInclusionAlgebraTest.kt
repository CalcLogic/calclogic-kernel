package org.calclogic.kernel.cli

import org.calclogic.kernel.lambdacalculo.ProofAnalogyEngine
import org.calclogic.kernel.lambdacalculo.Term
import org.calclogic.kernel.lambdacalculo.TypedA
import org.calclogic.kernel.lambdacalculo.TypedApp
import org.calclogic.kernel.lambdacalculo.TypedI
import org.calclogic.kernel.lambdacalculo.TypedS
import org.calclogic.kernel.lambdacalculo.Bracket
import org.calclogic.kernel.lambdacalculo.App
import org.calclogic.kernel.lambdacalculo.Sust
import org.calclogic.kernel.lambdacalculo.Var
import org.calclogic.kernel.parse.CombUtilities
import org.calclogic.kernel.spi.KernelContextHolder
import org.calclogic.kernel.spi.SymbolDef
import org.calclogic.kernel.spi.TheoremRef
import org.junit.jupiter.api.Assertions.assertEquals
import org.junit.jupiter.api.Assertions.assertFalse
import org.junit.jupiter.api.Assertions.assertNotNull
import org.junit.jupiter.api.Assertions.assertNull
import org.junit.jupiter.api.Assertions.assertThrows
import org.junit.jupiter.api.Assertions.assertTrue
import org.junit.jupiter.api.Assumptions.assumeTrue
import org.junit.jupiter.api.Test
import java.io.File

/**
 * Priority 2 verification: tests transitive theory inclusion, symbol/theorem visibility,
 * cycle rejection, inherited-axiom proofs, and cross-structure analogies across
 * Predicate Logic (1) -> Group Theory (84) -> Ring Theory (85) -> Field Theory (87).
 */
class TheoryInclusionAlgebraTest {

    private fun locateDump(): File? = listOf(
        File("../miniproyectoSepDic2017/dbSetTheoryArithmetic.sql"),
        File("../../miniproyectoSepDic2017/dbSetTheoryArithmetic.sql"),
        File("c:/Users/Asus/Desktop/maestria/tesis/miniproyectoSepDic2017/dbSetTheoryArithmetic.sql")
    ).firstOrNull { it.exists() && it.isFile }

    @Test
    fun fieldTheoryTransitivelyIncludesRingAndPredicateLogicFromDump() {
        val dumpFile = locateDump()
        assumeTrue(dumpFile != null, "dbSetTheoryArithmetic.sql not present")

        val loaded = SqlDumpLoader.load(dumpFile!!)
        val ctx = loaded.context

        // Dump defines: 1 (Predicate Logic) -> 85 (Ring Theory) -> 87 (Field Theory)
        //               1 -> 2 (Set Theory), 1 -> 95 (First Order Arithmetic)
        val fieldVisible = ctx.hierarchy.visibleTheoryIds(87)
        assertEquals(setOf(87, 85, 1), fieldVisible)

        val ringVisible = ctx.hierarchy.visibleTheoryIds(85)
        assertEquals(setOf(85, 1), ringVisible)

        // Field Theory must see Ring symbols (+ = 86, * = 88, 0 = 89, 1 = 90) and Predicate Logic symbols
        val fieldSymbolIds = ctx.symbols.getSymbolsByTheory(87).map { it.id }.toSet()
        assertTrue(86 in fieldSymbolIds, "Field Theory should inherit + (86) from Ring Theory")
        assertTrue(88 in fieldSymbolIds, "Field Theory should inherit * (88) from Ring Theory")
        assertTrue(89 in fieldSymbolIds, "Field Theory should inherit 0 (89) from Ring Theory")
        assertTrue(90 in fieldSymbolIds, "Field Theory should inherit 1 (90) from Ring Theory")
        assertTrue(2 in fieldSymbolIds, "Field Theory should inherit => (2) from Predicate Logic")
        assertFalse(96 in fieldSymbolIds, "Field Theory must NOT see First Order Arithmetic symbol S (96)")

        // Field Theory sees Ring theorems (RA.2, RA.3) and Field theorem (IA.1); Ring does NOT see IA.1
        assertNotNull(ctx.theorems.findByNumber("RA.2", 87))
        assertNotNull(ctx.theorems.findByNumber("RA.3", 87))
        assertNotNull(ctx.theorems.findByNumber("IA.1", 87))
        assertNull(ctx.theorems.findByNumber("IA.1", 85))
    }

    @Test
    fun fourLevelGroupRingFieldHierarchyRejectsCyclesAndSupportsInheritedProofAndAnalogy() {
        val dumpFile = locateDump()
        assumeTrue(dumpFile != null, "dbSetTheoryArithmetic.sql not present")

        val loaded = SqlDumpLoader.load(dumpFile!!)
        val ctx = loaded.context

        // Extend with Group Theory (84): 1 -> 84 -> 85 -> 87
        ctx.hierarchy.addInclusion(1, 84)
        ctx.hierarchy.addInclusion(84, 85)
        ctx.registerSymbol(SymbolDef(id = 840, type = "t->t->t", latexNotation = "\\bullet", arguments = 2, isInfix = true, theoryId = 84))
        ctx.registerSymbol(SymbolDef(id = 841, type = "t", latexNotation = "e", arguments = 0, theoryId = 84))
        ctx.registerTheorem(
            TheoremRef(
                number = "G.1",
                combinatorStatement = "= (\\Phi_{bb} \\Phi_{b} c_{840}) (\\Phi_{cb} c_{840} \\Phi_{cb})",
                name = "Commutativity of group op",
                theoryId = 84,
                isAxiom = true,
                isProved = true,
                constList = listOf(840)
            )
        )

        // Transitive closure now covers all 4 levels
        assertEquals(setOf(87, 85, 84, 1), ctx.hierarchy.visibleTheoryIds(87))
        assertNotNull(ctx.theorems.findByNumber("G.1", 87))
        assertTrue(ctx.symbols.getSymbolsByTheory(87).any { it.id == 840 })

        // Cycle and self-inclusion rejection
        assertThrows(IllegalArgumentException::class.java) { ctx.hierarchy.addInclusion(87, 84) }
        assertThrows(IllegalArgumentException::class.java) { ctx.hierarchy.addInclusion(87, 1) }
        assertThrows(IllegalArgumentException::class.java) { ctx.hierarchy.addInclusion(85, 85) }

        // Construct a real kernel-verified proof of RA.4 (0 + x = x) in Field Theory (87)
        // using inherited Ring Theory axioms RA.2 (x + y = y + x) and RA.3 (x + 0 = x),
        // then transfer it via ProofAnalogyEngine to automatically prove RA.11 (1 * x = x)!
        KernelContextHolder.withContext(ctx) {
            val ra2 = ctx.theorems.findByNumber("RA.2", 87)!!
            val ra3 = ctx.theorems.findByNumber("RA.3", 87)!!
            val ra4 = ctx.theorems.findByNumber("RA.4", 87)!!
            val ra9 = ctx.theorems.findByNumber("RA.9", 87)!!
            val ra10 = ctx.theorems.findByNumber("RA.10", 87)!!
            val ra11 = ctx.theorems.findByNumber("RA.11", 87)!!

            val axRa2 = CombUtilities.getTerm("A^{${ra2.combinatorStatement}}", "AdminTeoremas", ctx.symbols)!!
            val axRa3 = CombUtilities.getTerm("A^{${ra3.combinatorStatement}}", "AdminTeoremas", ctx.symbols)!!

            // Extract outer variables of RA.2: (x_a + x_b = x_b + x_a)
            val ra2Vars = ArrayList<Var>()
            var cur: Term = (axRa2.type() as App).q
            while (cur is Bracket) {
                ra2Vars.add(cur.x)
                cur = cur.t
            }
            val ra3Vars = ArrayList<Var>()
            cur = (axRa3.type() as App).q
            while (cur is Bracket) {
                ra3Vars.add(cur.x)
                cur = cur.t
            }
            val x = ra3Vars[0]
            val zero = CombUtilities.getTerm("c_{89}", "AdminTeoremas", ctx.symbols)!!

            // Instantiate RA.2 with [v0 := x, v1 := 0] -> [0 + x = x + 0] (or symmetric)
            val instRa2 = TypedApp(TypedI(Sust(ra2Vars, arrayListOf<Term>(x, zero))), axRa2)
            // Chain with RA.3 [x + 0 = x] (using Symmetry if needed)
            val proofRa4: Term = try {
                TypedApp(instRa2, axRa3)
            } catch (_: Exception) {
                TypedApp(TypedApp(TypedS(), instRa2), axRa3)
            }

            val expectedRa4 = CombUtilities.getTerm(ra4.combinatorStatement, "AdminTeoremas", ctx.symbols)!!
            assertEquals(expectedRa4.traducBD(), proofRa4.type().traducBD(), "Proof of RA.4 (0 + x = x) must match target")

            // Now build a TheoryLibraryProvider with Ring's multiplicative axioms RA.9 and RA.10
            // and verify ProofAnalogyEngine automatically proves RA.11 (1 * x = x)!
            val ra9Comb = CombUtilities.getTerm(ra9.combinatorStatement, "AdminTeoremas", ctx.symbols)!!
            val ra10Comb = CombUtilities.getTerm(ra10.combinatorStatement, "AdminTeoremas", ctx.symbols)!!
            val ra9Pure = ra9.pureCombinator!!
            val ra10Pure = ra10.pureCombinator!!

            val byPure = mapOf(
                ra9Pure to listOf(
                    ProofAnalogyEngine.CandidateTheorem(
                        "RA.9", ra9Pure, listOf(88),
                        TypedA(ra9Comb, ra9.variables, "RA.9", ra9.combinatorStatement)
                    )
                ),
                ra10Pure to listOf(
                    ProofAnalogyEngine.CandidateTheorem(
                        "RA.10", ra10Pure, listOf(88, 90),
                        TypedA(ra10Comb, ra10.variables, "RA.10", ra10.combinatorStatement)
                    )
                )
            )
            val provider = object : ProofAnalogyEngine.TheoryLibraryProvider {
                override fun findByPureCombinator(pureCombinator: String): List<ProofAnalogyEngine.CandidateTheorem> =
                    byPure[pureCombinator] ?: emptyList()

                override fun getConst(symbolId: Int): org.calclogic.kernel.lambdacalculo.Const {
                    val s = ctx.symbols.getSymbol(symbolId)!!
                    return org.calclogic.kernel.lambdacalculo.Const(symbolId, "c_{$symbolId}", s.type)
                }
            }
            val analogies = ProofAnalogyEngine.findAnalogies(proofRa4, provider)

            val expectedRa11 = CombUtilities.getTerm(ra11.combinatorStatement, "AdminTeoremas", ctx.symbols)!!
            val ra11Match = analogies.firstOrNull { it.targetStatement.traducBD() == expectedRa11.traducBD() }
            assertNotNull(ra11Match, "ProofAnalogyEngine should transfer RA.4 (0+x=x) to RA.11 (1*x=x)")
            assertEquals(88, ra11Match!!.operatorMapping[86])
            assertEquals(90, ra11Match.operatorMapping[89])
        }
    }
}
