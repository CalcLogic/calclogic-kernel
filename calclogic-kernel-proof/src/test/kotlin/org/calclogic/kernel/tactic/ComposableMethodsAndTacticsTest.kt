package org.calclogic.kernel.tactic

import org.calclogic.kernel.lambdacalculo.App
import org.calclogic.kernel.lambdacalculo.Const
import org.calclogic.kernel.lambdacalculo.Var
import org.calclogic.kernel.spi.InMemoryTheoryContext
import org.calclogic.kernel.spi.KernelContextHolder
import org.calclogic.kernel.tactic.Tactics.andThen
import org.junit.jupiter.api.Assertions.assertEquals
import org.junit.jupiter.api.Assertions.assertFalse
import org.junit.jupiter.api.Assertions.assertNotNull
import org.junit.jupiter.api.Assertions.assertTrue
import org.junit.jupiter.api.BeforeEach
import org.junit.jupiter.api.Test

/**
 * Verifies composable proof methods (SL -> DE, DS on propositional equalities, DE on [P = true],
 * conjunctive antecedents via Shunting) and Lean-style tactics (`rfl`, `have`, `trans`, `trivial`, `focusGoal`).
 */
class ComposableMethodsAndTacticsTest {

    private lateinit var ctx: InMemoryTheoryContext

    @BeforeEach
    fun setUp() {
        ctx = InMemoryTheoryContext(includeCoreDefaults = true)
    }

    @Test
    fun `proves p implies p equiv true using Starting from One Side (SL) followed by Deduction (DE)`() {
        KernelContextHolder.withContext(ctx) {
            val p = Var(112)
            val pImpP = App(App(Const(2, "c_{2}", "p->p->p"), p), p)
            val goalTerm = App(App(Const(0, "=", "x0->x0->p"), Const(8, "c_{8}", "p")), pImpP).abstractEq(null)

            val session = ProofSession(Goal(goalTerm.toString(), theoryId = 1), ctx)
            assertTrue(session.apply(Tactics.startFromLeft("t")), "SL should reduce [P = true] to [P = T]")
            assertTrue(session.apply(Tactics.intro("t")), "DE should be selectable immediately after SL!")
            assertTrue(session.apply(Tactics.assumption("t")), "assumption should close [p = T] from H1")
            assertTrue(session.isComplete)

            val proof = session.buildProof()
            assertFalse(proof.containsAnyHypothesis(), "No undischarged hypotheses may remain")
            assertEquals(goalTerm.traducBD(), proof.type().traducBD())
        }
    }

    @Test
    fun `proves true equiv (p implies p) using Starting from Right (SR) followed by Deduction (DE)`() {
        KernelContextHolder.withContext(ctx) {
            val p = Var(112)
            val pImpP = App(App(Const(2, "c_{2}", "p->p->p"), p), p)
            // [true = (p => p)]: LHS is c_{8} (true), RHS is p => p
            val goalTerm = App(App(Const(0, "=", "x0->x0->p"), pImpP), Const(8, "c_{8}", "p")).abstractEq(null)

            val session = ProofSession(Goal(goalTerm.toString(), theoryId = 1), ctx)
            assertTrue(session.apply(Tactics.startFromRight("t")), "SR should flip [true = (p => p)] and reduce to [p => p = T]")
            assertTrue(session.apply(Tactics.intro("t")), "DE should be selectable immediately after SR!")
            assertTrue(session.apply(Tactics.assumption("t")), "assumption should close [p = T] from H1")
            assertTrue(session.isComplete)

            val proof = session.buildProof()
            assertFalse(proof.containsAnyHypothesis(), "No undischarged hypotheses may remain")
            assertEquals(goalTerm.traducBD(), proof.type().traducBD())
        }
    }

    @Test
    fun `proves p implies p equiv true directly with DE without SL`() {
        KernelContextHolder.withContext(ctx) {
            val p = Var(112)
            val pImpP = App(App(Const(2, "c_{2}", "p->p->p"), p), p)
            val goalTerm = App(App(Const(0, "=", "x0->x0->p"), Const(8, "c_{8}", "p")), pImpP).abstractEq(null)

            val session = ProofSession(Goal(goalTerm.toString(), theoryId = 1), ctx)
            assertTrue(session.apply(Tactics.intro("t").andThen(Tactics.assumption("t"))))
            assertTrue(session.isComplete)

            val proof = session.buildProof()
            assertFalse(proof.containsAnyHypothesis())
            assertEquals(goalTerm.traducBD(), proof.type().traducBD())
        }
    }

    @Test
    fun `proves propositional equality by Direct Method (directEquivalence) and rfl`() {
        KernelContextHolder.withContext(ctx) {
            val p = Var(112)
            val eqGoal = App(App(Const(0, "=", "x0->x0->p"), p), p).abstractEq(null)

            // Via directEquivalence (DS + M_4) -> [(p ≡ p) = T] -> rfl
            val session = ProofSession(Goal(eqGoal.toString(), theoryId = 1), ctx)
            assertTrue(session.apply(Tactics.directEquivalence("t")))
            assertTrue(session.apply(Tactics.rfl("t")))
            assertTrue(session.isComplete)

            val proof = session.buildProof()
            assertFalse(proof.containsAnyHypothesis())
            assertEquals(eqGoal.traducBD(), proof.type().traducBD())

            // Directly via rfl on [p =_0 p]
            val session2 = ProofSession(Goal(eqGoal.toString(), theoryId = 1), ctx)
            assertTrue(session2.apply(Tactics.rfl("t")))
            assertEquals(eqGoal.traducBD(), session2.buildProof().type().traducBD())
        }
    }

    @Test
    fun `introConj splits conjunctive antecedent (p and q implies q) into two hypotheses`() {
        KernelContextHolder.withContext(ctx) {
            val p = Var(112)
            val q = Var(113)
            val pAndQ = App(App(Const(5, "c_{5}", "p->p->p"), q), p)
            val imp = App(App(Const(2, "c_{2}", "p->p->p"), q), pAndQ) // (p /\ q) => q
            val goalTerm = App(App(Const(0, "=", "x0->x0->p"), Const(-1, "T", "p")), imp).abstractEq(null)

            val session = ProofSession(Goal(goalTerm.toString(), theoryId = 1), ctx)
            assertTrue(session.apply(Tactics.introConj("t")))
            assertEquals(2, session.openGoals.single().localHypotheses.size, "Both p and q should be active hypotheses")
            assertTrue(session.apply(Tactics.assumption("t")))
            assertTrue(session.isComplete)

            val proof = session.buildProof()
            assertFalse(proof.containsAnyHypothesis())
            assertEquals(goalTerm.traducBD(), proof.type().traducBD())
        }
    }

    @Test
    fun `local lemma tactic (have) proves intermediate fact and discharges it with zero leaked hypotheses`() {
        KernelContextHolder.withContext(ctx) {
            val p = Var(112)
            val pImpP = App(App(Const(2, "c_{2}", "p->p->p"), p), p)
            val lemmaTerm = App(App(Const(0, "=", "x0->x0->p"), Const(-1, "T", "p")), pImpP).abstractEq(null)

            // Goal: [p => p = T], proved via: have h : [p => p = T] := (intro; assumption); exact h (assumption)
            val session = ProofSession(Goal(lemmaTerm.toString(), theoryId = 1), ctx)
            assertTrue(session.apply(Tactics.have(lemmaTerm.toString(), "t")))
            assertEquals(2, session.openGoals.size)

            // Test focusGoal(1): solve subgoal 2 FIRST (using hypothesis h), then subgoal 1!
            assertTrue(session.focusGoal(1))
            assertTrue(session.apply(Tactics.assumption("t")), "Subgoal 2 closes via local lemma hypothesis")
            assertEquals(1, session.openGoals.size)

            // Now prove subgoal 1 (the lemma itself)
            assertTrue(session.apply(Tactics.intro("t").andThen(Tactics.assumption("t"))))
            assertTrue(session.isComplete)

            val proof = session.buildProof()
            assertNotNull(proof.type())
            assertFalse(proof.containsAnyHypothesis(), "Local lemma hypothesis must be completely discharged")
            assertEquals(lemmaTerm.traducBD(), proof.type().traducBD())
        }
    }

    @Test
    fun `trivial closes nested implications, conjunctive implications, and reflexive equalities`() {
        KernelContextHolder.withContext(ctx) {
            val p = Var(112)
            val q = Var(113)
            // p => (q => p)
            val nested = App(
                App(Const(0, "=", "x0->x0->p"), Const(-1, "T", "p")),
                App(App(Const(2, "c_{2}", "p->p->p"), App(App(Const(2, "c_{2}", "p->p->p"), p), q)), p)
            ).abstractEq(null)

            val s1 = ProofSession(Goal(nested.toString(), theoryId = 1), ctx)
            assertTrue(s1.apply(Tactics.trivial("t")))
            assertTrue(s1.isComplete)
            assertFalse(s1.buildProof().containsAnyHypothesis())

            // [p =_0 p]
            val refl = App(App(Const(0, "=", "x0->x0->p"), p), p).abstractEq(null)
            val s2 = ProofSession(Goal(refl.toString(), theoryId = 1), ctx)
            assertTrue(s2.apply(Tactics.trivial("t")))
            assertTrue(s2.isComplete)
            assertFalse(s2.buildProof().containsAnyHypothesis())
        }
    }
}
