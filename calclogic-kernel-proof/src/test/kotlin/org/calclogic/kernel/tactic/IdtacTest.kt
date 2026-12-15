package org.calclogic.kernel.tactic

import org.calclogic.kernel.lambdacalculo.App
import org.calclogic.kernel.lambdacalculo.Const
import org.calclogic.kernel.lambdacalculo.Term
import org.calclogic.kernel.lambdacalculo.Var
import org.calclogic.kernel.spi.InMemoryTheoryContext
import org.calclogic.kernel.spi.KernelContextHolder
import org.calclogic.kernel.tactic.Tactics.andThen
import org.junit.jupiter.api.AfterEach
import org.junit.jupiter.api.Assertions.assertEquals
import org.junit.jupiter.api.Assertions.assertFalse
import org.junit.jupiter.api.Assertions.assertTrue
import org.junit.jupiter.api.BeforeEach
import org.junit.jupiter.api.Test

class IdtacTest {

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
    fun idtacReturnsSuccessWithSingleSubgoalEqualToInputGoal() {
        val goal = Goal("p = T", localHypotheses = listOf("p = T"), theoryId = 1)

        val result = Tactics.idtac().apply(goal, ctx)

        assertTrue(result is TacticResult.Success)
        val success = result as TacticResult.Success
        assertEquals(1, success.subgoals.size)
        assertEquals(goal, success.subgoals.single())
        assertTrue(success.subgoals.single() === goal)

        // Validator is the identity on the single sub-proof: no proof term is invented.
        val subProof: Term = Var(112)
        assertEquals(subProof, success.validate(listOf(subProof)))
        assertTrue(success.validate(listOf(subProof)) === subProof)
    }

    @Test
    fun idtacAndThenAssumptionClosesGoalThroughProofSession() {
        val p = Var(112)
        val goalTerm = truthEq(imp(p, p))

        // Reference: intro ; assumption closes the goal on its own.
        val reference = ProofSession(Goal(goalTerm.traducBD().toString()), ctx)
        assertTrue(reference.apply(Tactics.intro()))
        assertTrue(reference.apply(Tactics.assumption()))
        assertTrue(reference.isComplete)

        // Same proof with idtac inserted before assumption: idtac ; assumption.
        val session = ProofSession(Goal(goalTerm.traducBD().toString()), ctx)
        assertTrue(session.apply(Tactics.intro()))
        assertTrue(session.apply(Tactics.idtac().andThen(Tactics.assumption())))
        assertTrue(session.isComplete)
        assertFalse(session.containsSorry)

        val proof = session.buildProof()
        assertFalse(proof.containsAnyHypothesis())
        assertEquals(goalTerm.traducBD(), proof.type().traducBD())
        assertEquals(goalTerm.traducBD(), reference.buildProof().type().traducBD())
    }

    @Test
    fun idtacAloneLeavesSessionIncomplete() {
        val p = Var(112)
        val goalTerm = truthEq(imp(p, p))
        val session = ProofSession(Goal(goalTerm.traducBD().toString()), ctx)

        assertTrue(session.apply(Tactics.idtac()))

        assertFalse(session.isComplete)
        assertEquals(1, session.openGoals.size)
        assertEquals(session.rootGoal, session.openGoals.single())
        assertFalse(session.containsSorry)
    }
}
