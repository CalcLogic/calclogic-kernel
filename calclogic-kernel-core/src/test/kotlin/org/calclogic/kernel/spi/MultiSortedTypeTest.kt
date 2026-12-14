package org.calclogic.kernel.spi

import org.calclogic.kernel.diagnostics.KernelError
import org.calclogic.kernel.lambdacalculo.App
import org.calclogic.kernel.lambdacalculo.Const
import org.calclogic.kernel.lambdacalculo.TypeVerificationException
import org.calclogic.kernel.lambdacalculo.Var
import org.calclogic.kernel.parse.TypeUtilities
import org.junit.jupiter.api.Assertions.assertEquals
import org.junit.jupiter.api.Assertions.assertThrows
import org.junit.jupiter.api.Assertions.assertTrue
import org.junit.jupiter.api.Test

/**
 * Verifies multi-sorted type support in CalcLogic's kernel (Scalar, Vec, Prog, Real, etc.)
 * alongside 100% backward compatibility with legacy `p`, `t`, and polymorphic `x0`, `x1`.
 */
class MultiSortedTypeTest {

    @Test
    fun typeUtilitiesParsesLegacyAndMultiSortedSignatures() {
        // Legacy signatures
        val eqType = TypeUtilities.getTerm("x0->x0->p")
        assertTrue(eqType is App)

        // Multi-sorted signatures
        val scalarMul = TypeUtilities.getTerm("Scalar->Vec->Vec")
        assertTrue(scalarMul is App)
        assertEquals("Scalar", ((scalarMul as App).q as Const).con)

        val wpType = TypeUtilities.getTerm("Prog->p->p")
        assertTrue(wpType is App)
        assertEquals("Prog", ((wpType as App).q as Const).con)

        val higherOrder = TypeUtilities.getTerm("(Real->Real)->Real->Real")
        assertTrue(higherOrder is App)
    }

    @Test
    fun multiSortedTypeCheckingAcceptsWellTypedAndRejectsIllTypedExpressions() {
        val ctx = InMemoryTheoryContext(includeCoreDefaults = true)
        // Linear Algebra multi-sorted symbols
        ctx.registerSymbol(SymbolDef(3001, "Scalar", "3", 0, theoryId = 203))
        ctx.registerSymbol(SymbolDef(3002, "Vec", "\\vec{0}", 0, theoryId = 203))
        ctx.registerSymbol(SymbolDef(3003, "Vec->Vec->Vec", "\\oplus", 2, true, theoryId = 203))
        ctx.registerSymbol(SymbolDef(3004, "Scalar->Vec->Vec", "\\odot", 2, true, theoryId = 203))
        // Hoare Logic multi-sorted symbols
        ctx.registerSymbol(SymbolDef(3101, "Prog", "\\mathbf{skip}", 0, theoryId = 202))
        ctx.registerSymbol(SymbolDef(3102, "Prog->p->p", "wp", 2, false, theoryId = 202))

        val three = Const(3001, "c_{3001}", "Scalar")
        val zeroVec = Const(3002, "c_{3002}", "Vec")
        val vAdd = Const(3003, "c_{3003}", "Vec->Vec->Vec")
        val sMul = Const(3004, "c_{3004}", "Scalar->Vec->Vec")
        val skip = Const(3101, "c_{3101}", "Prog")
        val wp = Const(3102, "c_{3102}", "Prog->p->p")
        val q = Var(113)

        // Well-typed: 3 ⊙ (0_v ⊕ 0_v) : Vec
        val wellTypedVec = App(App(sMul, three), App(App(vAdd, zeroVec), zeroVec))
        assertEquals("Vec", wellTypedVec.getType(ctx.symbols))

        // Well-typed: wp(skip, q) : p
        val wellTypedWp = App(App(wp, skip), q)
        assertEquals("p", wellTypedWp.getType(ctx.symbols))

        // Ill-typed: 3 ⊕ 0_v (adding a Scalar to a Vec!) -> must fail with E_TYPE_MISMATCH
        val illTypedAdd = App(App(vAdd, three), zeroVec)
        val ex1 = assertThrows(TypeVerificationException::class.java) {
            illTypedAdd.getType(ctx.symbols)
        }
        assertEquals("E_TYPE_MISMATCH", ex1.errorCode)
        val err1 = ex1.kernelError as KernelError.TypeMismatch
        assertEquals("Vec", err1.expectedType)
        assertEquals("Scalar", err1.actualType)

        // Ill-typed: wp(3, q) (passing a Scalar where a Prog is expected!) -> must fail with E_TYPE_MISMATCH
        val illTypedWp = App(App(wp, three), q)
        val ex2 = assertThrows(TypeVerificationException::class.java) {
            illTypedWp.getType(ctx.symbols)
        }
        assertEquals("E_TYPE_MISMATCH", ex2.errorCode)
        val err2 = ex2.kernelError as KernelError.TypeMismatch
        assertEquals("Prog", err2.expectedType)
        assertEquals("Scalar", err2.actualType)
    }
}
