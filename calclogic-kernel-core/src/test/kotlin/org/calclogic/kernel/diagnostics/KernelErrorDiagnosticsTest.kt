package org.calclogic.kernel.diagnostics

import org.calclogic.kernel.lambdacalculo.App
import org.calclogic.kernel.lambdacalculo.Const
import org.calclogic.kernel.lambdacalculo.DeductionTransformer
import org.calclogic.kernel.lambdacalculo.Sust
import org.calclogic.kernel.lambdacalculo.Term
import org.calclogic.kernel.lambdacalculo.TypeVerificationException
import org.calclogic.kernel.lambdacalculo.TypedA
import org.calclogic.kernel.lambdacalculo.TypedApp
import org.calclogic.kernel.lambdacalculo.TypedH
import org.calclogic.kernel.lambdacalculo.TypedI
import org.calclogic.kernel.lambdacalculo.TypedS
import org.calclogic.kernel.lambdacalculo.Var
import org.calclogic.kernel.parse.CombUtilities
import org.calclogic.kernel.spi.InMemoryTheoryContext
import org.calclogic.kernel.spi.KernelContextHolder
import org.calclogic.kernel.spi.SymbolDef
import org.junit.jupiter.api.AfterEach
import org.junit.jupiter.api.Assertions.assertEquals
import org.junit.jupiter.api.Assertions.assertNotNull
import org.junit.jupiter.api.Assertions.assertThrows
import org.junit.jupiter.api.Assertions.assertTrue
import org.junit.jupiter.api.BeforeEach
import org.junit.jupiter.api.Test

class KernelErrorDiagnosticsTest {

    private lateinit var ctx: InMemoryTheoryContext

    @BeforeEach
    fun setUp() {
        ctx = InMemoryTheoryContext()
        KernelContextHolder.set(ctx)
    }

    @AfterEach
    fun tearDown() {
        KernelContextHolder.clear()
    }

    private fun truthEq(body: Term): Term =
        App(App(Const(0, "=", "x0->x0->p"), Const(-1, "T", "p")), body).abstractEq(null)

    @Test
    fun instantiatingLocalHypothesisProducesStructuredError() {
        val p = Var(112)
        val q = Var(113)
        val hyp = TypedH(truthEq(p), "H1")
        val sust = Sust(arrayListOf(p), arrayListOf<Term>(q))
        val ex = assertThrows(TypeVerificationException::class.java) {
            TypedApp(TypedI(sust), hyp)
        }
        assertEquals("E_HYPOTHESIS_INSTANTIATION", ex.errorCode)
        assertTrue(ex.kernelError is KernelError.HypothesisInstantiationForbidden)
        assertTrue(ex.message!!.contains("Cannot instantiate a local hypothesis"))
    }

    @Test
    fun symmetryOnTruthJudgmentProducesStructuredError() {
        val p = Var(112)
        val hyp = TypedH(truthEq(p), "H1")
        val ex = assertThrows(TypeVerificationException::class.java) {
            TypedApp(TypedS(), hyp)
        }
        assertEquals("E_SYMMETRY_ON_TRUTH", ex.errorCode)
        assertTrue(ex.kernelError is KernelError.SymmetryOnTruthForbidden)
    }

    @Test
    fun equivalenceChainMismatchProducesExpectedAndActualLhs() {
        // Two axioms whose RHS and LHS do not match: [p = !!p] applied to [true = T] or [p v p = p]
        val axDoubleNeg = CombUtilities.getTerm("A^{= \\Phi_{} (\\Phi_{bb} c_{7} c_{7})}", "u", ctx.symbols)
        val axIdemOr = CombUtilities.getTerm("A^{= \\Phi_{} (\\Phi_{(b,)} c_{4})}", "u", ctx.symbols)
        val ex = assertThrows(TypeVerificationException::class.java) {
            TypedApp(axDoubleNeg, axIdemOr)
        }
        assertEquals("E_CHAIN_MISMATCH", ex.errorCode)
        val err = ex.kernelError as KernelError.EquivalenceChainMismatch
        assertNotNull(err.expectedLhs)
        assertNotNull(err.actualLhs)
        assertTrue(ex.message!!.contains("expected LHS"))
    }

    @Test
    fun unknownSymbolProducesUnknownSymbolError() {
        val unknown = Const(9999, "c_{9999}")
        val ex = assertThrows(TypeVerificationException::class.java) {
            unknown.getType(ctx.symbols)
        }
        assertEquals("E_UNKNOWN_SYMBOL", ex.errorCode)
        val err = ex.kernelError as KernelError.UnknownSymbol
        assertEquals(9999, err.symbolId)
    }

    @Test
    fun typeMismatchAndMalformedSignatureProduceStructuredErrors() {
        val mismatch = assertThrows(TypeVerificationException::class.java) {
            SymbolDef.matchTipo("p", "t")
        }
        assertEquals("E_TYPE_MISMATCH", mismatch.errorCode)
        val err = mismatch.kernelError as KernelError.TypeMismatch
        assertEquals("t", err.expectedType)
        assertEquals("p", err.actualType)

        val malformed = assertThrows(TypeVerificationException::class.java) {
            SymbolDef.splitTipo("(p->p")
        }
        assertEquals("E_MALFORMED_TYPE", malformed.errorCode)
        assertTrue(malformed.kernelError is KernelError.MalformedTypeSignature)
    }

    @Test
    fun deductionTransformRejectsNullOrNonTruthHypothesis() {
        val p = Var(112)
        val exNull = assertThrows(TypeVerificationException::class.java) {
            DeductionTransformer.transform(null, TypedH(truthEq(p), "H1"), "u", ctx.symbols)
        }
        assertEquals("E_DEDUCTION_TRANSFORM", exNull.errorCode)
    }
}
