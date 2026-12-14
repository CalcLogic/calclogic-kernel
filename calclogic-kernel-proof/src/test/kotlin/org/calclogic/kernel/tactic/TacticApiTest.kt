package org.calclogic.kernel.tactic

import org.calclogic.kernel.spi.InMemoryTheoryContext
import org.junit.jupiter.api.Assertions.assertEquals
import org.junit.jupiter.api.Assertions.assertTrue
import org.junit.jupiter.api.Test

class TacticApiTest {

    @Test
    fun `LCF tactic produces subgoals and validates discharged proof`() {
        val ctx = InMemoryTheoryContext()
        val assumeAntecedent = Tactic<String> { goal, _ ->
            if (!goal.targetStatement.contains("=>")) {
                TacticResult.Failure("Target is not an implication")
            } else {
                val parts = goal.targetStatement.split("=>").map { it.trim() }
                val subgoal = Goal(
                    targetStatement = parts[1],
                    localHypotheses = goal.localHypotheses + parts[0],
                    theoryId = goal.theoryId
                )
                TacticResult.Success(listOf(subgoal)) { subproofs ->
                    "D^{${parts[0]}} (${subproofs.single()})"
                }
            }
        }

        val result = assumeAntecedent.apply(Goal("p => p"), ctx)
        assertTrue(result is TacticResult.Success)
        val success = result as TacticResult.Success
        assertEquals(1, success.subgoals.size)
        assertEquals(listOf("p"), success.subgoals[0].localHypotheses)
        assertEquals("D^{p} (H^{p})", success.validate(listOf("H^{p}")))
    }
}
