package org.calclogic.kernel.tactic

import org.calclogic.kernel.diagnostics.KernelError
import org.calclogic.kernel.lambdacalculo.App
import org.calclogic.kernel.lambdacalculo.Bracket
import org.calclogic.kernel.lambdacalculo.Const
import org.calclogic.kernel.lambdacalculo.DeductionTransformer
import org.calclogic.kernel.lambdacalculo.Sust
import org.calclogic.kernel.lambdacalculo.TypeVerificationException
import org.calclogic.kernel.lambdacalculo.TypedA
import org.calclogic.kernel.lambdacalculo.TypedApp
import org.calclogic.kernel.lambdacalculo.TypedH
import org.calclogic.kernel.lambdacalculo.TypedI
import org.calclogic.kernel.lambdacalculo.TypedL
import org.calclogic.kernel.lambdacalculo.TypedM
import org.calclogic.kernel.lambdacalculo.Var
import org.calclogic.kernel.parse.CombUtilities
import org.calclogic.kernel.smt.PropositionalSatOracle
import org.calclogic.kernel.smt.SmtLib2Translator
import org.calclogic.kernel.smt.SmtResult
import org.calclogic.kernel.smt.Z3SmtOracle
import org.calclogic.kernel.spi.InMemoryTheoryContext
import org.calclogic.kernel.spi.KernelContextHolder
import org.calclogic.kernel.spi.SymbolDef
import org.junit.jupiter.api.Assertions.assertEquals
import org.junit.jupiter.api.Assertions.assertFalse
import org.junit.jupiter.api.Assertions.assertThrows
import org.junit.jupiter.api.Assertions.assertTrue
import org.junit.jupiter.api.BeforeEach
import org.junit.jupiter.api.Test

/**
 * Regression tests directly encoding every counterexample discovered during the
 * adversarial soundness audit (C2, C3, H2, H3, M2).
 */
class AuditRegressionTest {

    private lateinit var ctx: InMemoryTheoryContext

    @BeforeEach
    fun setUp() {
        ctx = InMemoryTheoryContext(includeCoreDefaults = true)
        ctx.registerSymbol(SymbolDef(40, "t->t->t", "+", 2, true, theoryId = 1))
        ctx.registerSymbol(SymbolDef(41, "t", "0", 0, false, theoryId = 1))
    }

    @Test
    fun `C2 - ProofAuditor detects sorry hidden inside TypedM from directEquivalence`() {
        KernelContextHolder.withContext(ctx) {
            val p = Var(112)
            val q = Var(113)
            val falseGoal = App(App(Const(0, "=", "x0->x0->p"), q), p).abstractEq(null)

            val session = ProofSession(Goal(falseGoal.toString(), theoryId = 1), ctx)
            assertTrue(session.apply(Tactics.directEquivalence("t")))
            assertTrue(session.apply(Tactics.sorry("t"), isSorryTactic = true))
            val proof = session.buildProof()

            val report = ProofAuditor.audit(proof, ctx)
            assertTrue(report.containsSorry, "Auditor MUST detect sorry inside TypedM(4): ${report.toHumanSummary()}")
            assertFalse(report.isSoundAndClosed, "Proof containing sorry inside TypedM MUST NOT be marked sound & closed")
        }
    }

    @Test
    fun `C2 - ProofAuditor flags unregistered fabricated axioms as not strictly certified`() {
        KernelContextHolder.withContext(ctx) {
            val bogus = CombUtilities.getTerm("A^{= c_{8} c_{9}}", "t", ctx.symbols)!!
            val report = ProofAuditor.audit(bogus, ctx)
            assertFalse(report.isStrictlyCertified, "Unregistered axiom A^{= c_{8} c_{9}} must NOT be strictly certified")
            assertTrue(report.unregisteredAxioms.isNotEmpty())
        }
    }

    @Test
    fun `C3a - Tactics exact rejects closing goal p with hypothesis q (variable identity preserved)`() {
        KernelContextHolder.withContext(ctx) {
            val p = Var(112)
            val q = Var(113)
            val falseImp = App(App(Const(2, "c_{2}", "p->p->p"), p), q) // q => p
            val goalTerm = App(App(Const(0, "=", "x0->x0->p"), Const(-1, "T", "p")), falseImp).abstractEq(null)
            val hypQ = App(App(Const(0, "=", "x0->x0->p"), Const(-1, "T", "p")), q).abstractEq(null)

            val session = ProofSession(Goal(goalTerm.toString(), theoryId = 1), ctx)
            assertTrue(session.apply(Tactics.intro("t")))
            assertFalse(
                session.apply(Tactics.exact(TypedH(hypQ, "H1"), "t")),
                "Tactics.exact MUST NOT allow [q = T] to close [p = T]"
            )
            assertFalse(session.isComplete)
        }
    }

    @Test
    fun `C3b - RewriteEngine avoids capturing free variable z (Var 122) in Leibniz hole`() {
        KernelContextHolder.withContext(ctx) {
            val x = Var(120)
            val a = Var(97)
            val z = Var(122)
            val plus = Const(40, "c_{40}", "t->t->t")
            val zero = Const(41, "c_{41}", "t")

            // Rule ADD.0 : [x + 0 = x]
            val addZeroEq = App(App(Const(0, "=", "x0->x0->p"), x), App(App(plus, zero), x)).abstractEq(null)
            val addZeroRule = CombUtilities.getTerm("A^{${addZeroEq.traducBD()}}", "t", ctx.symbols)!!

            // False goal: [(a + 0) + z = a + a] (contains free z = Var(122)!)
            val goalLhs = App(App(plus, z), App(App(plus, zero), a))
            val goalRhs = App(App(plus, a), a)
            val falseGoal = App(App(Const(0, "=", "x0->x0->p"), goalRhs), goalLhs).abstractEq(null)

            val session = ProofSession(Goal(falseGoal.toString(), theoryId = 1), ctx)
            assertTrue(session.apply(RewriteEngine.rw(addZeroRule, user = "t")))
            assertFalse(
                session.isComplete,
                "Rewriting (a + 0) + z with ADD.0 MUST yield [a + z = a + a], NOT capture z and close [a + a = a + a]!"
            )
        }
    }

    @Test
    fun `H2 - Bracket sust respects variable shadowing`() {
        val z = Var(122)
        val zero = Const(41, "c_{41}", "t")
        val shadowed = Bracket(z, z) // \lambda z. z
        val afterSust = shadowed.sust(z, zero)
        assertEquals(shadowed, afterSust, "Bracket.sust must NOT substitute past a shadowing binder")
    }

    @Test
    fun `H3 - DeductionTransformer rejects malformed hypothesis T = false`() {
        KernelContextHolder.withContext(ctx) {
            val flippedHyp = App(App(Const(0, "=", "x0->x0->p"), Const(9, "c_{9}", "p")), Const(-1, "T", "p"))
            val leaf = TypedH(flippedHyp, "H1")
            assertThrows(TypeVerificationException::class.java) {
                DeductionTransformer.transform(flippedHyp, leaf, "t", ctx.symbols)
            }
        }
    }

    @Test
    fun `M2 - PropositionalSatOracle handles abstractEq Brackets and Z3SmtOracle parses negative ints`() {
        val p = Var(112)
        val pImpP = App(App(Const(2, "c_{2}", "p->p->p"), p), p)
        val abstracted = App(App(Const(0, "=", "x0->x0->p"), Const(-1, "T", "p")), pImpP).abstractEq(null)
        val res = PropositionalSatOracle().checkValidity(abstracted, emptyList(), ctx.symbols)
        assertTrue(res is SmtResult.Valid, "PropositionalSatOracle must handle abstractEq Brackets, got $res")

        val parsed = Z3SmtOracle.parseSimpleModel("(model\n  (define-fun x () Int (- 1))\n  (define-fun p () Bool false)\n)")
        assertEquals("(- 1)", parsed["x"])
        assertEquals("false", parsed["p"])
    }

    @Test
    fun `H1 - matchTipo unifies polymorphic type vars and rejects inconsistent higher-order types`() {
        val ex = assertThrows(TypeVerificationException::class.java) {
            SymbolDef.matchTipo("Scalar->Vec", "x0->x0")
        }
        assertEquals("E_TYPE_MISMATCH", ex.kernelError.code)
        assertEquals("Scalar->Scalar", SymbolDef.matchTipo("Scalar->Scalar", "x0->x0"))
        assertEquals("Scalar->Vec", SymbolDef.matchTipo("Scalar -> Vec", "x0 -> x1"))
    }

    @Test
    fun `H1 - polymorphic equality refines variable type across conjuncts and rejects Scalar vs Vec`() {
        KernelContextHolder.withContext(ctx) {
            ctx.registerSymbol(SymbolDef(501, "Scalar", "0_s", 0, false, theoryId = 1))
            ctx.registerSymbol(SymbolDef(502, "Vec", "0_v", 0, false, theoryId = 1))
            val x = Var(120)
            val eqPoly = Const(15, "c_{15}", "x0->x0->p")
            val zeroS = Const(501, "c_{501}", "Scalar")
            val zeroV = Const(502, "c_{502}", "Vec")
            // (x = 0_s) /\ (x = 0_v) -> x is refined to Scalar in left conjunct, so right conjunct must fail
            val leftEq = App(App(eqPoly, zeroS), x)
            val rightEq = App(App(eqPoly, zeroV), x)
            val conj = App(App(Const(5, "c_{5}", "p->p->p"), rightEq), leftEq)
            val ex = assertThrows(TypeVerificationException::class.java) {
                conj.getType(ctx.symbols)
            }
            assertEquals("E_TYPE_MISMATCH", ex.kernelError.code)
        }
    }

    @Test
    fun `H1 - Bracket checkType does not leak bound variable type into sibling subterms`() {
        KernelContextHolder.withContext(ctx) {
            ctx.registerSymbol(SymbolDef(503, "(t->p)->p", "H", 1, false, theoryId = 1))
            ctx.registerSymbol(SymbolDef(504, "t->p", "P_t", 1, false, theoryId = 1))
            val x = Var(120)
            // (\lambda x. P_t(x)) binds x : t, while sibling uses x : p in (x /\ H(\lambda x. P_t(x)))
            val boundPart = App(Const(503, "c_{503}", "(t->p)->p"), Bracket(x, App(Const(504, "c_{504}", "t->p"), x)))
            val expr = App(App(Const(5, "c_{5}", "p->p->p"), x), boundPart)
            // Must succeed because x inside Bracket is local and does not pollute sibling x : p
            assertEquals("p", expr.getType(ctx.symbols))
        }
    }

    @Test
    fun `C1b - TypedM 10 eliminates term equality cleanly even with free Var 69 and TypedH`() {
        KernelContextHolder.withContext(ctx) {
            val eVar = Var(69) // 'E' — previously collided with hardcoded Var(69) in TypedM(10)
            val y = Var(121)
            val eq15 = App(App(Const(15, "c_{15}", "x0->x0->p"), y), eVar)
            val hypEq = App(App(Const(0, "=", "x0->x0->p"), Const(-1, "T", "p")), eq15)
            val hypProof = TypedH(hypEq, "H1")

            val elim = TypedM(10, 1, hypProof, "", "t")
            val resultType = elim.type() as App
            assertEquals(eVar, resultType.q.body(), "TypedM(10) LHS must be E (Var 69)")
            assertEquals(y, (resultType.p as App).q.body(), "TypedM(10) RHS must be y (Var 121)")
            assertTrue(elim.containsAnyHypothesis(), "TypedM(10) must preserve subproof reference for auditing/hypotheses")
        }
    }

    @Test
    fun `H3 - DeductionTransformer throws E_VARIABLE_CAPTURE on quantifier capture in replacement`() {
        KernelContextHolder.withContext(ctx) {
            ctx.registerSymbol(SymbolDef(505, "t->p", "P_pred", 1, false, theoryId = 1))
            val x = Var(120)
            val z = Var(122)
            // Hypothesis H: [P_pred(x) = T] where x is free in H
            val hBody = App(Const(505, "c_{505}", "t->p"), x) // well-typed proposition with free x
            val hEq = App(App(Const(0, "=", "x0->x0->p"), Const(-1, "T", "p")), hBody).abstractEq(null)
            val leaf = TypedH(hEq, "H1")
            // Leibniz context \lambda z. (\lambda x. z) — binds x around hole z!
            val capturingContext = Bracket(z, Bracket(x, z))
            val leibApp = TypedApp(TypedL(capturingContext), leaf)

            val ex = assertThrows(TypeVerificationException::class.java) {
                DeductionTransformer.transform(hEq, leibApp, "t", ctx.symbols)
            }
            assertTrue(ex.kernelError is KernelError.VariableCapture, "Expected VariableCapture, got ${ex.kernelError}")
            assertEquals("E_VARIABLE_CAPTURE", ex.kernelError.code)
        }
    }

    @Test
    fun `M1 - Tactics rfl closes term equality reflexivity x eq15 x`() {
        KernelContextHolder.withContext(ctx) {
            val x = Var(120)
            val eq15 = App(App(Const(15, "c_{15}", "x0->x0->p"), x), x)
            val goalTerm = App(App(Const(0, "=", "x0->x0->p"), Const(-1, "T", "p")), eq15).abstractEq(null)

            val session = ProofSession(Goal(goalTerm.toString(), theoryId = 1), ctx)
            assertTrue(session.apply(Tactics.rfl("t")), "Tactics.rfl must close [(x =_{15} x) = T]")
            assertTrue(session.isComplete)
            val proof = session.buildProof()
            val report = ProofAuditor.audit(proof, ctx)
            assertTrue(report.isSoundAndClosed, "rfl proof of x =_{15} x must be sound and closed: ${report.toHumanSummary()}")
        }
    }

    @Test
    fun `M2 - SmtLib2Translator rejects quantifiers c_62 cleanly and Z3 returns Unknown`() {
        val x = Var(120)
        val quant = App(
            App(App(Const(62, "c_{62}", "p"), Bracket(x, Const(8, "c_{8}", "p"))), Bracket(x, Const(8, "c_{8}", "p"))),
            Const(5, "c_{5}", "p->p->p")
        )
        val goalTerm = App(App(Const(0, "=", "x0->x0->p"), Const(-1, "T", "p")), quant)
        assertThrows(IllegalArgumentException::class.java) {
            SmtLib2Translator.buildRefutationScript(goalTerm, emptyList(), ctx.symbols)
        }
        val res = Z3SmtOracle().checkValidity(goalTerm, emptyList(), ctx.symbols)
        assertTrue(res is SmtResult.Unknown, "Z3SmtOracle must return Unknown on quantified formulas, got $res")
    }

    @Test
    fun `C1a - TypedApp rejects ill-typed instantiation inside TCB constructor and ProofAuditor catches ill-typed leaf`() {
        KernelContextHolder.withContext(ctx) {
            ctx.registerSymbol(SymbolDef(511, "Scalar", "0_s", 0, false, theoryId = 1))
            ctx.registerSymbol(SymbolDef(512, "Vec", "0_v", 0, false, theoryId = 1))
            ctx.registerSymbol(SymbolDef(513, "Scalar->Scalar->Scalar", "+_s", 2, true, theoryId = 1))
            val x = Var(120)
            val plusS = Const(513, "c_{513}", "Scalar->Scalar->Scalar")
            val zeroS = Const(511, "c_{511}", "Scalar")
            val zeroV = Const(512, "c_{512}", "Vec")

            // Well-typed scalar axiom: [x +_s 0_s = x]
            val scalarAxEq = App(App(Const(0, "=", "x0->x0->p"), x), App(App(plusS, zeroS), x)).abstractEq(null)
            val scalarAx = CombUtilities.getTerm("A^{${scalarAxEq.traducBD()}}", "t", ctx.symbols)!!

            // Instantiating bound scalar var with 0_v : Vec must be rejected directly by TypedApp!
            val boundVar = ((scalarAx.type() as App).q as Bracket).x
            val badInst = TypedI(Sust(listOf(boundVar), listOf(zeroV)))
            val ex = assertThrows(TypeVerificationException::class.java) {
                TypedApp(badInst, scalarAx)
            }
            assertEquals("E_TYPE_MISMATCH", ex.kernelError.code)

            // Standalone ill-typed TypedA leaf must also be caught by ProofAuditor
            val illTypedEq = App(App(Const(0, "=", "x0->x0->p"), zeroV), zeroS).abstractEq(null)
            val badLeaf = TypedA(illTypedEq)
            val report = ProofAuditor.audit(badLeaf, ctx)
            assertFalse(report.isSoundAndClosed, "ProofAuditor must reject ill-typed leaf")
            assertTrue(report.typeError != null && report.typeError!!.contains("E_TYPE_MISMATCH"))
        }
    }

    @Test
    fun `H2 - TypedI handles out-of-order Sust and Bracket fresh avoids collisions`() {
        KernelContextHolder.withContext(ctx) {
            val p = Var(112)
            val q = Var(113)
            val imp = App(App(Const(2, "c_{2}", "p->p->p"), p), q) // q => p
            val axEq = App(App(Const(0, "=", "x0->x0->p"), imp), imp).abstractEq(null)
            val ax = CombUtilities.getTerm("A^{${axEq.traducBD()}}", "t", ctx.symbols)!!

            val ordered = TypedApp(TypedI(Sust(listOf(p, q), listOf(Const(8, "c_{8}", "p"), Const(9, "c_{9}", "p")))), ax)
            val reversed = TypedApp(TypedI(Sust(listOf(q, p), listOf(Const(9, "c_{9}", "p"), Const(8, "c_{8}", "p")))), ax)
            assertEquals(
                ordered.type().traducBD(),
                reversed.type().traducBD(),
                "Out-of-order Sust [q, p := false, true] must equal [p, q := true, false]"
            )

            // Bracket.fresh must update max[0] even when x.indice == n so sibling fresh() does not collide with inner y
            val x = Var(120)
            val y = Var(121)
            val expr = App(Bracket(x, y), x)
            val freshIdx = expr.fresh(x.indice, intArrayOf(0))
            assertTrue(freshIdx != x.indice && freshIdx != y.indice, "fresh() must not collide with x or inner y, got $freshIdx")
        }
    }
}
