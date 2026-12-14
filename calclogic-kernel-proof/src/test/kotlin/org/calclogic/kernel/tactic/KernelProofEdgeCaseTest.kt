package org.calclogic.kernel.tactic

import org.calclogic.kernel.lambdacalculo.App
import org.calclogic.kernel.lambdacalculo.Const
import org.calclogic.kernel.lambdacalculo.Term
import org.calclogic.kernel.lambdacalculo.Var
import org.calclogic.kernel.parse.CombUtilities
import org.calclogic.kernel.smt.PropositionalSatOracle
import org.calclogic.kernel.smt.SmtResult
import org.calclogic.kernel.spi.InMemoryTheoryContext
import org.calclogic.kernel.spi.KernelContextHolder
import org.calclogic.kernel.spi.SymbolDef
import org.junit.jupiter.api.Assertions.assertEquals
import org.junit.jupiter.api.Assertions.assertFalse
import org.junit.jupiter.api.Assertions.assertNotNull
import org.junit.jupiter.api.Assertions.assertNull
import org.junit.jupiter.api.Assertions.assertThrows
import org.junit.jupiter.api.Assertions.assertTrue
import org.junit.jupiter.api.BeforeEach
import org.junit.jupiter.api.Test

/**
 * Exhaustive edge-case tests for [RewriteEngine], [ProofSession], [Tactics], and [PropositionalSatOracle].
 */
class KernelProofEdgeCaseTest {

    private lateinit var ctx: InMemoryTheoryContext

    @BeforeEach
    fun setUp() {
        ctx = InMemoryTheoryContext(includeCoreDefaults = true)
        ctx.registerSymbol(SymbolDef(40, "t->t->t", "+", 2, true, theoryId = 1))
        ctx.registerSymbol(SymbolDef(41, "t", "0", 0, false, theoryId = 1))
        ctx.registerSymbol(SymbolDef(42, "t->t", "dbl", 1, false, theoryId = 1))
    }

    @Test
    fun `nonlinear rewrite pattern (x + x = dbl(x)) matches (a + a) but rejects (a + b)`() {
        KernelContextHolder.withContext(ctx) {
            val x = Var(120)
            val a = Var(97)
            val b = Var(98)
            val plus = Const(40, "c_{40}", "t->t->t")
            val dbl = Const(42, "c_{42}", "t->t")

            val pattern = App(App(plus, x), x) // x + x
            val targetSame = App(App(plus, a), a) // a + a
            val targetDiff = App(App(plus, a), b) // a + b

            val matchSame = RewriteEngine.matchTerm(pattern, targetSame, setOf(120))
            assertNotNull(matchSame, "Nonlinear pattern x + x must match a + a")
            assertEquals(a, matchSame!![120])

            val matchDiff = RewriteEngine.matchTerm(pattern, targetDiff, setOf(120))
            assertNull(matchDiff, "Nonlinear pattern x + x MUST NOT match a + b")
        }
    }

    @Test
    fun `simp terminates cleanly on cyclic commutativity rule (x + y = y + x) without hanging`() {
        KernelContextHolder.withContext(ctx) {
            // Commutativity: [x + y = y + x]
            val x = Var(120)
            val y = Var(121)
            val plus = Const(40, "c_{40}", "t->t->t")
            val commEq = App(App(Const(0, "=", "x0->x0->p"), App(App(plus, x), y)), App(App(plus, y), x)).abstractEq(null)
            val commRule = CombUtilities.getTerm("A^{${commEq.traducBD()}}", "t", ctx.symbols)!!

            // Goal: [a + b = c] (cannot close, commRule loops forever if unbounded)
            val a = Var(97)
            val b = Var(98)
            val c = Var(99)
            val goalEq = App(App(Const(0, "=", "x0->x0->p"), c), App(App(plus, b), a)).abstractEq(null)
            val session = ProofSession(Goal(goalEq.toString(), theoryId = 1), ctx)

            // Must terminate within maxSteps = 5 without hanging or throwing
            val applied = session.apply(RewriteEngine.simp(listOf(commRule), maxSteps = 5, user = "t"))
            assertTrue(applied, "Bounded simp should apply up to maxSteps and stop cleanly")
            assertFalse(session.isComplete, "Goal [a + b = c] must remain open after cyclic commutativity rewrites")
        }
    }

    @Test
    fun `ProofSession undo restores containsSorry flag and rejects buildProof when incomplete`() {
        KernelContextHolder.withContext(ctx) {
            val p = Var(112)
            val q = Var(113)
            val impl = App(App(Const(2, "c_{2}", "p->p->p"), p), q) // q => p
            val goalEq = App(App(Const(0, "=", "x0->x0->p"), Const(-1, "T", "p")), impl).abstractEq(null)

            val session = ProofSession(Goal(goalEq.toString(), theoryId = 1), ctx)
            assertFalse(session.undo(), "undo() at root must return false")
            assertThrows(IllegalStateException::class.java) { session.buildProof() }

            assertTrue(session.apply(Tactics.sorry("t"), isSorryTactic = true))
            assertTrue(session.isComplete)
            assertTrue(session.containsSorry)
            assertFalse(session.apply(Tactics.intro("t")), "apply() after completion must return false")

            assertTrue(session.undo(), "undo() after sorry must succeed")
            assertFalse(session.isComplete)
            assertFalse(session.containsSorry, "undo() must restore containsSorry to false")
        }
    }

    @Test
    fun `PropositionalSatOracle handles 4-variable tautologies, contradictions, and biconditionals`() {
        val p = Var(112)
        val q = Var(113)
        val r = Var(114)
        val s = Var(115)
        val eqv = Const(1, "c_{1}", "p->p->p")
        val imp = Const(2, "c_{2}", "p->p->p")
        val orOp = Const(4, "c_{4}", "p->p->p")
        val andOp = Const(5, "c_{5}", "p->p->p")
        val notOp = Const(7, "c_{7}", "p->p")

        val oracle = PropositionalSatOracle()

        // De Morgan tautology: ¬(p ∧ q) ≡ (¬p ∨ ¬q)
        val demorgan = App(
            App(eqv, App(App(orOp, App(notOp, q)), App(notOp, p))),
            App(notOp, App(App(andOp, q), p))
        )
        assertTrue(oracle.checkValidity(demorgan, emptyList(), ctx.symbols) is SmtResult.Valid)

        // Contradiction: p ∧ ¬p -> Counterexample
        val contra = App(App(andOp, App(notOp, p)), p)
        val resContra = oracle.checkValidity(contra, emptyList(), ctx.symbols)
        assertTrue(resContra is SmtResult.Counterexample, "Expected counterexample for p ∧ ¬p, got $resContra")

        // 4-variable transitive implication: ((p => q) /\ (q => r) /\ (r => s)) => (p => s)
        val pq = App(App(imp, q), p)
        val qr = App(App(imp, r), q)
        val rs = App(App(imp, s), r)
        val ps = App(App(imp, s), p)
        val hyp = App(App(andOp, rs), App(App(andOp, qr), pq))
        val trans4 = App(App(imp, ps), hyp)
        assertTrue(oracle.checkValidity(trans4, emptyList(), ctx.symbols) is SmtResult.Valid)
    }
}
