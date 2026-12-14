package org.calclogic.kernel.tactic

import org.calclogic.kernel.lambdacalculo.App
import org.calclogic.kernel.lambdacalculo.Bracket
import org.calclogic.kernel.lambdacalculo.Const
import org.calclogic.kernel.lambdacalculo.DeductionTransformer
import org.calclogic.kernel.lambdacalculo.TypeVerificationException
import org.calclogic.kernel.lambdacalculo.TypedH
import org.calclogic.kernel.lambdacalculo.Var
import org.calclogic.kernel.parse.CombUtilities
import org.calclogic.kernel.smt.PropositionalSatOracle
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
}
