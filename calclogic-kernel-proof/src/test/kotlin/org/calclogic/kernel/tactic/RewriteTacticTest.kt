package org.calclogic.kernel.tactic

import org.calclogic.kernel.lambdacalculo.App
import org.calclogic.kernel.lambdacalculo.Const
import org.calclogic.kernel.lambdacalculo.Term
import org.calclogic.kernel.lambdacalculo.Var
import org.calclogic.kernel.parse.CombUtilities
import org.calclogic.kernel.spi.InMemoryTheoryContext
import org.calclogic.kernel.spi.KernelContextHolder
import org.calclogic.kernel.spi.SymbolDef
import org.junit.jupiter.api.AfterEach
import org.junit.jupiter.api.Assertions.assertEquals
import org.junit.jupiter.api.Assertions.assertFalse
import org.junit.jupiter.api.Assertions.assertNotNull
import org.junit.jupiter.api.Assertions.assertTrue
import org.junit.jupiter.api.BeforeEach
import org.junit.jupiter.api.Test

class RewriteTacticTest {

    private lateinit var ctx: InMemoryTheoryContext

    @BeforeEach
    fun setUp() {
        ctx = InMemoryTheoryContext(includeCoreDefaults = true)
        // Register Hoare wp symbols for multi-step simp test: App(App(wp, Q:p), S:t) : p
        ctx.registerSymbol(SymbolDef(2101, "p->t->p", "wp", 2, false, 3, 9, "\\text{wp}(%(na2), %(na1))", 1))
        ctx.registerSymbol(SymbolDef(2102, "t->t->t", ";", 2, true, 3, 6, "%(a2) %(op) %(a1)", 1))
        ctx.registerSymbol(SymbolDef(2103, "t", "\\mathbf{skip}", 0, false, 3, 3, "%(op)", 1))
        KernelContextHolder.set(ctx)
    }

    @AfterEach
    fun tearDown() {
        KernelContextHolder.clear()
    }

    @Test
    fun rwAutomaticallySynthesizesInstantiationAndLeibnizForDoubleNegation() {
        // Goal: (!!p) \/ q = p \/ q
        val p = Var(112)
        val q = Var(113)
        val not = Const(7, "c_{7}", "p->p")
        val or = Const(4, "c_{4}", "p->p->p")
        val lhs = App(App(or, q), App(not, App(not, p)))
        val rhs = App(App(or, q), p)
        val goalTerm = App(App(Const(0, "=", "x0->x0->p"), rhs), lhs).abstractEq(null)

        // Rule: !!x = x  (3.12: = \Phi_{} (\Phi_{bb} c_{7} c_{7}))
        val axDoubleNeg = CombUtilities.getTerm("A^{= \\Phi_{} (\\Phi_{bb} c_{7} c_{7})}", "u", ctx.symbols)!!

        val session = ProofSession(Goal(goalTerm.toString()), ctx)
        assertTrue(session.apply(RewriteEngine.rw(axDoubleNeg)))
        assertTrue(session.isComplete, "Single rw [double_neg] should close (!!p v q = p v q) immediately")

        val proof = session.buildProof()
        assertFalse(proof.containsAnyHypothesis())
        assertEquals(goalTerm.traducBD(), proof.type().traducBD())
    }

    @Test
    fun rwReverseWorksWithSymmetry() {
        // Goal: p = !!p  using reverse rw [<- double_neg]
        val p = Var(112)
        val not = Const(7, "c_{7}", "p->p")
        val goalTerm = App(App(Const(0, "=", "x0->x0->p"), App(not, App(not, p))), p).abstractEq(null)
        val axDoubleNeg = CombUtilities.getTerm("A^{= \\Phi_{} (\\Phi_{bb} c_{7} c_{7})}", "u", ctx.symbols)!!

        val session = ProofSession(Goal(goalTerm.toString()), ctx)
        assertTrue(session.apply(RewriteEngine.rw(axDoubleNeg, reverse = true)))
        assertTrue(session.isComplete)
        assertEquals(goalTerm.traducBD(), session.buildProof().type().traducBD())
    }

    @Test
    fun simpAutomaticallyProvesHoareSkipSequentialIdentityInOneCall() {
        // WP.1: wp(skip, Q) = Q
        val s1 = Var(116)
        val s2 = Var(117)
        val q = Var(113)
        val wp = Const(2101, "c_{2101}", "p->t->p")
        val seq = Const(2102, "c_{2102}", "t->t->t")
        val skip = Const(2103, "c_{2103}", "t")

        val eqWp1 = App(App(Const(0, "=", "x0->x0->p"), q), App(App(wp, q), skip)).abstractEq(null)
        val axWp1 = CombUtilities.getTerm("A^{${eqWp1.traducBD()}}", "u", ctx.symbols)!!

        val eqWp3 = App(
            App(Const(0, "=", "x0->x0->p"), App(App(wp, App(App(wp, q), s2)), s1)),
            App(App(wp, q), App(App(seq, s2), s1))
        ).abstractEq(null)
        val axWp3 = CombUtilities.getTerm("A^{${eqWp3.traducBD()}}", "u", ctx.symbols)!!

        // Goal: wp(skip ; (S ; skip), Q) = wp(S, Q)  — requires 4 nested rewrites + Leibniz automatically!
        val innerSeq = App(App(seq, skip), s1)
        val outerSeq = App(App(seq, innerSeq), skip)
        val lhs = App(App(wp, q), outerSeq)
        val rhs = App(App(wp, q), s1)
        val goalTerm = App(App(Const(0, "=", "x0->x0->p"), rhs), lhs).abstractEq(null)

        val session = ProofSession(Goal(goalTerm.toString()), ctx)
        assertTrue(session.apply(RewriteEngine.simp(listOf(axWp3, axWp1))))
        assertTrue(session.isComplete, "simp([WP.3, WP.1]) openGoals=${session.openGoals}, lastError=${session.snapshot().lastError}")

        val proof = session.buildProof()
        assertNotNull(proof)
        assertFalse(proof.containsAnyHypothesis())
        assertEquals(goalTerm.traducBD(), proof.type().traducBD())
    }
}
