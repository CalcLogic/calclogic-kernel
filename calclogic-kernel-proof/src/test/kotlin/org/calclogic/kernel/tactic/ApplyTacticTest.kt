package org.calclogic.kernel.tactic

import org.calclogic.kernel.lambdacalculo.App
import org.calclogic.kernel.lambdacalculo.Const
import org.calclogic.kernel.lambdacalculo.Term
import org.calclogic.kernel.lambdacalculo.Var
import org.calclogic.kernel.spi.InMemoryTheoryContext
import org.calclogic.kernel.spi.KernelContextHolder
import org.calclogic.kernel.spi.TheoremRef
import org.junit.jupiter.api.AfterEach
import org.junit.jupiter.api.Assertions.assertEquals
import org.junit.jupiter.api.Assertions.assertFalse
import org.junit.jupiter.api.Assertions.assertTrue
import org.junit.jupiter.api.BeforeEach
import org.junit.jupiter.api.Test

class ApplyTacticTest {

    private lateinit var ctx: InMemoryTheoryContext

    @BeforeEach
    fun setUp() {
        ctx = InMemoryTheoryContext(includeCoreDefaults = true)

        val q = Var(113)
        val h = imp(q, q) // antecedent H := q => q (provable via intro ; assumption)
        val theoremStmt = truthEq(imp(h, q)) // [( (q => q) => q ) = T]
        ctx.registerTheorem(
            TheoremRef(
                number = "T.1",
                combinatorStatement = theoremStmt.traducBD().toString(),
                variables = ";q",
                isAxiom = true,
                theoryId = 1
            )
        )

        KernelContextHolder.set(ctx)
    }

    @AfterEach
    fun tearDown() {
        KernelContextHolder.clear()
    }

    private fun truthEq(body: Term): Term =
        App(App(Const(0, "=", "x0->x0->p"), Const(-1, "T", "p")), body).abstractEq(null)

    private fun imp(a: Term, b: Term): Term =
        App(App(Const(2, "c_{2}", "p->p->p"), b), a)

    @Test
    fun applyTheoremBackwardChainsToProvableAntecedent() {
        val q = Var(113)
        val h = imp(q, q)
        val goalTerm = truthEq(q) // [q = T]

        val session = ProofSession(Goal(goalTerm.toString()), ctx)
        assertTrue(session.apply(Tactics.applyTheorem("T.1")))
        assertEquals(1, session.openGoals.size)
        assertEquals(truthEq(h).toString(), session.openGoals[0].targetStatement)

        // Close the subgoal [(q => q) = T] via intro ; assumption.
        assertTrue(session.apply(Tactics.intro()))
        assertTrue(session.apply(Tactics.assumption()))
        assertTrue(session.isComplete)
        assertFalse(session.containsSorry)

        val proof = session.buildProof()
        assertFalse(proof.containsAnyHypothesis())
        assertEquals(goalTerm.traducBD(), proof.type().traducBD())
    }

    @Test
    fun applyTheoremFailsWhenConclusionDiffers() {
        val p = Var(112)
        val q = Var(113)
        // [(p => p) = T]: consequent p != goal q
        val theoremStmt = truthEq(imp(p, p))
        ctx.registerTheorem(
            TheoremRef(
                number = "T.2",
                combinatorStatement = theoremStmt.traducBD().toString(),
                variables = ";p",
                isAxiom = true,
                theoryId = 1
            )
        )

        val result = Tactics.applyTheorem("T.2").apply(Goal(truthEq(q).toString()), ctx)
        assertTrue(result is TacticResult.Failure)
    }

    @Test
    fun applyTheoremFailsForUnknownTheoremAndNonTruthGoal() {
        val q = Var(113)

        // Unknown theorem number on a valid truth goal.
        val unknown = Tactics.applyTheorem("NOPE").apply(Goal(truthEq(q).toString()), ctx)
        assertTrue(unknown is TacticResult.Failure)

        // Non-truth goal [q = p] (no trailing T) => failure before any theorem lookup.
        val p = Var(112)
        val nonTruthGoal = App(App(Const(0, "=", "x0->x0->p"), q), p).abstractEq(null)
        val nonTruth = Tactics.applyTheorem("T.1").apply(Goal(nonTruthGoal.toString()), ctx)
        assertTrue(nonTruth is TacticResult.Failure)
    }
}
