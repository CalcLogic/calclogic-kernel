package org.calclogic.kernel.lambdacalculo

import org.calclogic.kernel.parse.CombUtilities
import org.calclogic.kernel.parse.TypeUtilities
import org.calclogic.kernel.spi.InMemoryTheoryContext
import org.calclogic.kernel.spi.KernelContextHolder
import org.calclogic.kernel.spi.SymbolDef
import org.junit.jupiter.api.Assertions.assertEquals
import org.junit.jupiter.api.Assertions.assertFalse
import org.junit.jupiter.api.Assertions.assertNotNull
import org.junit.jupiter.api.Assertions.assertThrows
import org.junit.jupiter.api.Assertions.assertTrue
import org.junit.jupiter.api.BeforeEach
import org.junit.jupiter.api.Test

/**
 * Exhaustive soundness and edge-case test suite for the Trusted Computing Base (TCB).
 *
 * Verifies that invalid derivations are always rejected with structured [KernelError]s,
 * that nested deductions, nonlinear substitutions, and multi-sorted higher-order types
 * behave soundly, and that no hypothesis can escape discharge.
 */
class KernelSoundnessEdgeCaseTest {

    private lateinit var ctx: InMemoryTheoryContext

    @BeforeEach
    fun setUp() {
        ctx = InMemoryTheoryContext(includeCoreDefaults = true)
        ctx.registerSymbol(SymbolDef(501, "Scalar", "0_s", 0, theoryId = 203))
        ctx.registerSymbol(SymbolDef(502, "Vec", "0_v", 0, theoryId = 203))
        ctx.registerSymbol(SymbolDef(503, "Vec->Vec->Vec", "\\oplus", 2, true, theoryId = 203))
        ctx.registerSymbol(SymbolDef(504, "Scalar->Vec->Vec", "\\odot", 2, true, theoryId = 203))
        ctx.registerSymbol(SymbolDef(505, "(Scalar->Vec)->Scalar->Vec", "apply_fn", 2, false, theoryId = 203))
        ctx.registerSymbol(SymbolDef(507, "x0->x0->p", "=_{poly}", 2, true, theoryId = 203))
    }

    @Test
    fun `rejects symmetry on truth judgment with E_SYMMETRY_ON_TRUTH`() {
        KernelContextHolder.withContext(ctx) {
            // Note: [= T c_{8}] is explicitly allowed by M_3, whereas [= T (¬false)] must be rejected
            val truthAx = CombUtilities.getTerm("A^{= T (c_{7} c_{9})}", "t", ctx.symbols)
            val ex = assertThrows(TypeVerificationException::class.java) {
                TypedApp(TypedS(), truthAx)
            }
            assertEquals("E_SYMMETRY_ON_TRUTH", ex.errorCode)
        }
    }

    @Test
    fun `rejects mismatched transitivity chain with E_CHAIN_MISMATCH`() {
        KernelContextHolder.withContext(ctx) {
            val step1 = CombUtilities.getTerm("A^{= c_{8} c_{9}}", "t", ctx.symbols)
            val step2 = CombUtilities.getTerm("A^{= (c_{7} c_{8}) (c_{7} c_{9})}", "t", ctx.symbols)
            val ex = assertThrows(TypeVerificationException::class.java) {
                TypedApp(step1, step2)
            }
            assertEquals("E_CHAIN_MISMATCH", ex.errorCode)
        }
    }

    @Test
    fun `rejects instantiating a local hypothesis TypedH with TypedI`() {
        KernelContextHolder.withContext(ctx) {
            val hypEq = CombUtilities.getTerm("= (\\Phi_{K} T) \\Phi_{}", "t", ctx.symbols) // [p = T]
            val hypLeaf = TypedH(hypEq, "H1")
            val vars = ArrayList<Var>(listOf(Var(112)))
            val terms = ArrayList<Term>(listOf(Const(9, "c_{9}", "p")))
            val subst = TypedI(Sust(vars, terms))
            val ex = assertThrows(TypeVerificationException::class.java) {
                TypedApp(subst, hypLeaf)
            }
            assertNotNull(ex.kernelError, "Expected structured KernelError when instantiating TypedH")
            assertTrue(
                ex.errorCode == "E_HYPOTHESIS_INSTANTIATION" || ex.errorCode == "E_INVALID_APPLICATION",
                "Unexpected error code: ${ex.errorCode}"
            )
        }
    }

    @Test
    fun `nested TypedD discharges only its own hypothesis and preserves outer hypothesis`() {
        KernelContextHolder.withContext(ctx) {
            val p = Var(112) // p
            val q = Var(113) // q
            val h1Eq = App(App(Const(0, "=", "x0->x0->p"), Const(-1, "T", "p")), p).abstractEq(null)
            val h2Eq = App(App(Const(0, "=", "x0->x0->p"), Const(-1, "T", "p")), q).abstractEq(null)

            // Prove p => (q => p): inner proof uses H1 (p), not H2 (q)
            val leafH1 = TypedH(h1Eq, "H1")
            val innerD = TypedD(h2Eq, leafH1, "t", ctx.symbols)
            // After discharging H2, H1 must STILL be present in innerD's translated proof!
            assertTrue(innerD.containsAnyHypothesis(), "Outer hypothesis H1 must still be open after inner TypedD")

            val outerD = TypedD(h1Eq, innerD, "t", ctx.symbols)
            // After discharging H1, no hypotheses remain open!
            assertFalse(outerD.containsAnyHypothesis(), "No hypotheses should remain after discharging both H2 and H1")
            assertNotNull(outerD.type(), "Outer nested TypedD must have a valid proven type")
        }
    }

    @Test
    fun `discharging wrong hypothesis does NOT erase an unrelated active TypedH`() {
        KernelContextHolder.withContext(ctx) {
            val p = Var(112)
            val q = Var(113)
            val h1Eq = App(App(Const(0, "=", "x0->x0->p"), Const(-1, "T", "p")), p).abstractEq(null)
            val h2Eq = App(App(Const(0, "=", "x0->x0->p"), Const(-1, "T", "p")), q).abstractEq(null)

            val leafH1 = TypedH(h1Eq, "H1")
            val dProof = TypedD(h2Eq, leafH1, "t", ctx.symbols)
            assertTrue(dProof.containsAnyHypothesis(), "Unrelated hypothesis H1 must remain flagged as undischarged")
        }
    }

    @Test
    fun `TypedApp rejects applying TypedS to a non-equality term with E_NOT_EQUALITY`() {
        KernelContextHolder.withContext(ctx) {
            val notAnEq = Const(8, "c_{8}", "p")
            val ex = assertThrows(TypeVerificationException::class.java) {
                TypedS(notAnEq)
            }
            assertEquals("E_NOT_EQUALITY", ex.errorCode)
        }
    }

    @Test
    fun `multi-sorted type parser handles higher-order arrows and rejects mismatched sorts`() {
        val higherOrder = TypeUtilities.getTerm("(Scalar->Vec)->Scalar->Vec")
        assertNotNull(higherOrder)
        assertTrue(higherOrder is App)

        assertThrows(org.antlr.v4.runtime.misc.ParseCancellationException::class.java) {
            TypeUtilities.getTerm("Scalar->")
        }
        val malformedSplit = assertThrows(TypeVerificationException::class.java) {
            SymbolDef.splitTipo("(Scalar->Vec")
        }
        assertEquals("E_MALFORMED_TYPE", malformedSplit.errorCode)

        // Type mismatch: 0_s ⊕ 0_v (Scalar passed where Vec expected)
        KernelContextHolder.withContext(ctx) {
            val badApp = App(
                App(Const(503, "c_{503}", "Vec->Vec->Vec"), Const(501, "c_{501}", "Scalar")),
                Const(502, "c_{502}", "Vec")
            )
            val ex = assertThrows(TypeVerificationException::class.java) {
                badApp.getType(HashMap(), ctx.symbols)
            }
            assertEquals("E_TYPE_MISMATCH", ex.errorCode)
        }
    }

    @Test
    fun `polymorphic equality rejects comparing Scalar with Vec and infers polymorphic return sorts`() {
        KernelContextHolder.withContext(ctx) {
            val badEq = App(
                App(Const(507, "c_{507}", "x0->x0->p"), Const(501, "c_{501}", "Scalar")),
                Const(502, "c_{502}", "Vec")
            )
            val ex = assertThrows(TypeVerificationException::class.java) {
                badEq.getType(HashMap(), ctx.symbols)
            }
            assertEquals("E_TYPE_MISMATCH", ex.errorCode)

            // Polymorphic identity id : x0 -> x0 applied to Vec must infer return sort "Vec"
            ctx.registerSymbol(SymbolDef(506, "x0->x0", "id", 1, false, theoryId = 203))
            val idVec = App(Const(506, "c_{506}", "x0->x0"), Const(502, "c_{502}", "Vec"))
            assertEquals("Vec", idVec.getType(HashMap(), ctx.symbols))
        }
    }

    @Test
    fun `polymorphic equality accepts comparing two Vec terms`() {
        KernelContextHolder.withContext(ctx) {
            val vecEq = App(
                App(Const(507, "c_{507}", "x0->x0->p"), Const(502, "c_{502}", "Vec")),
                App(App(Const(504, "c_{504}", "Scalar->Vec->Vec"), Const(501, "c_{501}", "Scalar")), Const(502, "c_{502}", "Vec"))
            )
            assertEquals("p", vecEq.getType(HashMap(), ctx.symbols))
        }
    }
}
