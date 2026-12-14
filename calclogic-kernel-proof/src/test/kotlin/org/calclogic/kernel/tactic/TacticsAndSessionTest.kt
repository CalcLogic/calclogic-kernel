package org.calclogic.kernel.tactic

import org.calclogic.kernel.lambdacalculo.App
import org.calclogic.kernel.lambdacalculo.Const
import org.calclogic.kernel.lambdacalculo.Term
import org.calclogic.kernel.lambdacalculo.TypedD
import org.calclogic.kernel.lambdacalculo.Var
import org.calclogic.kernel.spi.InMemoryTheoryContext
import org.calclogic.kernel.spi.KernelContextHolder
import org.calclogic.kernel.tactic.Tactics.andThen
import org.calclogic.kernel.tactic.Tactics.orElse
import org.junit.jupiter.api.AfterEach
import org.junit.jupiter.api.Assertions.assertEquals
import org.junit.jupiter.api.Assertions.assertFalse
import org.junit.jupiter.api.Assertions.assertNotNull
import org.junit.jupiter.api.Assertions.assertTrue
import org.junit.jupiter.api.BeforeEach
import org.junit.jupiter.api.Test

class TacticsAndSessionTest {

    private lateinit var ctx: InMemoryTheoryContext

    @BeforeEach
    fun setUp() {
        ctx = InMemoryTheoryContext(includeCoreDefaults = true)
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
    fun proofSessionProvesImplicationReflexivityAndSupportsUndo() {
        val p = Var(112)
        val goalTerm = truthEq(imp(p, p))
        val session = ProofSession(Goal(goalTerm.traducBD().toString()), ctx)

        // Applying assumption before intro must fail cleanly with diagnostic
        assertFalse(session.apply(Tactics.assumption()))
        assertNotNull(session.snapshot().lastError)

        // intro -> opens subgoal [p = T] with hypothesis [p = T]
        assertTrue(session.apply(Tactics.intro()))
        assertEquals(1, session.openGoals.size)
        assertEquals(1, session.openGoals[0].localHypotheses.size)

        // undo restores original goal
        assertTrue(session.undo())
        assertEquals(0, session.stepCount)
        assertEquals(0, session.openGoals[0].localHypotheses.size)

        // Now complete with intro + assumption
        assertTrue(session.apply(Tactics.intro()))
        assertTrue(session.apply(Tactics.assumption()))
        assertTrue(session.isComplete)
        assertFalse(session.containsSorry)

        val proof = session.buildProof()
        assertTrue(proof is TypedD)
        assertFalse(proof.containsAnyHypothesis())
        assertEquals(goalTerm.traducBD(), proof.type().abstractEq(null).traducBD())
    }

    @Test
    fun repeatIntroAndThenAssumptionProvesNestedImplicationKCombinator() {
        // Prove p => (q => p) in one compound tactic: repeat(intro()) ; assumption()
        val p = Var(112)
        val q = Var(113)
        val goalTerm = truthEq(imp(p, imp(q, p)))
        val session = ProofSession(Goal(goalTerm.toString()), ctx)

        val compound = Tactics.repeat(Tactics.intro()).andThen(Tactics.assumption())
        assertTrue(session.apply(compound))
        assertTrue(session.isComplete)

        val proof = session.buildProof()
        assertFalse(proof.containsAnyHypothesis())
        assertEquals(goalTerm.traducBD(), proof.type().traducBD())
    }

    @Test
    fun sorryMarksSessionIncompleteWhilePreservingSoundnessFlag() {
        val p = Var(112)
        val q = Var(113)
        val goalTerm = truthEq(imp(p, q))
        val session = ProofSession(Goal(goalTerm.traducBD().toString()), ctx)

        assertTrue(session.apply(Tactics.intro()))
        assertTrue(session.apply(Tactics.sorry(), isSorryTactic = true))
        assertTrue(session.isComplete)
        assertTrue(session.containsSorry)
        assertEquals("LCF(sorry)", session.toArtifact().methodTree)

        // Proof term still carries the explicit SORRY hypothesis — kernel never mistakes it for a proved theorem
        val sketched = session.buildProof()
        assertTrue(sketched.containsAnyHypothesis())
    }

    @Test
    fun orElseCombinatorFallsBackCleanly() {
        val p = Var(112)
        val goalTerm = truthEq(imp(p, p))
        val session = ProofSession(Goal(goalTerm.traducBD().toString()), ctx)

        val tactic = Tactics.assumption().orElse(Tactics.intro().andThen(Tactics.assumption()))
        assertTrue(session.apply(tactic))
        assertTrue(session.isComplete)
        assertEquals(goalTerm.traducBD(), session.buildProof().type().traducBD())
    }
}
