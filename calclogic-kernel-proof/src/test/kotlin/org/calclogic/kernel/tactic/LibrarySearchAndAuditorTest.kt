package org.calclogic.kernel.tactic

import org.calclogic.kernel.lambdacalculo.App
import org.calclogic.kernel.lambdacalculo.Const
import org.calclogic.kernel.lambdacalculo.TypedH
import org.calclogic.kernel.lambdacalculo.Var
import org.calclogic.kernel.spi.InMemoryTheoryContext
import org.calclogic.kernel.spi.KernelContextHolder
import org.calclogic.kernel.spi.SymbolDef
import org.calclogic.kernel.spi.TheoremRef
import org.calclogic.kernel.tactic.Tactics.andThen
import org.junit.jupiter.api.Assertions.assertEquals
import org.junit.jupiter.api.Assertions.assertFalse
import org.junit.jupiter.api.Assertions.assertTrue
import org.junit.jupiter.api.BeforeEach
import org.junit.jupiter.api.Test

/**
 * Tests [LibrarySearchEngine] (`exact?`, `rw?`, `search`) and [ProofAuditor] (`#print axioms`).
 */
class LibrarySearchAndAuditorTest {

    private lateinit var ctx: InMemoryTheoryContext

    @BeforeEach
    fun setUp() {
        ctx = InMemoryTheoryContext(includeCoreDefaults = true)
        ctx.registerSymbol(SymbolDef(601, "t->t->t", "+", 2, true, theoryId = 1))
        ctx.registerSymbol(SymbolDef(602, "t", "0", 0, false, theoryId = 1))
        ctx.registerSymbol(SymbolDef(603, "t->t", "f", 1, false, theoryId = 1))

        val x = Var(120)
        val zero = Const(602, "c_{602}", "t")
        val plus = Const(601, "c_{601}", "t->t->t")

        // Register axiom ADD.0 : [x + 0 = x]
        val addZeroEq = App(App(Const(0, "=", "x0->x0->p"), x), App(App(plus, zero), x)).abstractEq(null)
        ctx.registerTheorem(
            TheoremRef(
                number = "ADD.0",
                name = "Right Additive Identity",
                combinatorStatement = addZeroEq.traducBD().toString(),
                variables = ";x",
                isAxiom = true,
                isProved = true,
                theoryId = 1
            )
        )
    }

    @Test
    fun `LibrarySearchEngine rwSearch finds ADD_0 and its returned tactic closes f(a + 0) = f(a)`() {
        KernelContextHolder.withContext(ctx) {
            val a = Var(97)
            val zero = Const(602, "c_{602}", "t")
            val plus = Const(601, "c_{601}", "t->t->t")
            val f = Const(603, "c_{603}", "t->t")

            // Goal: [f(a + 0) = f(a)]
            val goalEq = App(
                App(Const(0, "=", "x0->x0->p"), App(f, a)),
                App(f, App(App(plus, zero), a))
            ).abstractEq(null)
            val goal = Goal(goalEq.toString(), theoryId = 1)

            val suggestions = LibrarySearchEngine.search(goal, ctx)
            assertTrue(suggestions.isNotEmpty(), "Expected at least one suggestion from LibrarySearchEngine")
            val best = suggestions.first()
            assertEquals("ADD.0", best.theoremNumber)
            assertTrue(best.closesGoal, "Top suggestion should close [f(a + 0) = f(a)] in one step")

            // Actually apply the suggested tactic in a ProofSession and audit the result!
            val session = ProofSession(goal, ctx)
            assertTrue(session.apply(best.tactic))
            assertTrue(session.isComplete)
            val proof = session.buildProof()

            val report = ProofAuditor.audit(proof, ctx)
            assertTrue(report.isSoundAndClosed, report.toHumanSummary())
            assertFalse(report.containsSorry)
            assertTrue(report.axiomsUsed.contains("ADD.0"), "Expected ADD.0 in axiomsUsed: ${report.axiomsUsed}")
            assertTrue(report.usedLeibniz)
            assertTrue(report.usedInstantiation)
        }
    }

    @Test
    fun `ProofAuditor distinguishes sound closed proofs from sorry and undischarged TypedH`() {
        KernelContextHolder.withContext(ctx) {
            val p = Var(112)
            val pImpP = App(App(Const(2, "c_{2}", "p->p->p"), p), p)
            val goalEq = App(App(Const(0, "=", "x0->x0->p"), Const(-1, "T", "p")), pImpP).abstractEq(null)

            // 1. Sound closed proof via DE
            val closedSession = ProofSession(Goal(goalEq.toString(), theoryId = 1), ctx)
            assertTrue(closedSession.apply(Tactics.intro("t").andThen(Tactics.assumption("t"))))
            val closedReport = ProofAuditor.audit(closedSession.buildProof(), ctx)
            assertTrue(closedReport.isSoundAndClosed, closedReport.toHumanSummary())
            assertTrue(closedReport.usedDeduction)
            assertFalse(closedReport.containsSorry)
            assertTrue(closedReport.undischargedHypotheses.isEmpty())

            // 2. Incomplete proof using sorry
            val sorrySession = ProofSession(Goal(goalEq.toString(), theoryId = 1), ctx)
            assertTrue(sorrySession.apply(Tactics.sorry("t"), isSorryTactic = true))
            val sorryReport = ProofAuditor.audit(sorrySession.buildProof(), ctx)
            assertFalse(sorryReport.isSoundAndClosed)
            assertTrue(sorryReport.containsSorry)

            // 3. Raw undischarged hypothesis TypedH
            val rawHyp = TypedH(goalEq, "H1")
            val hypReport = ProofAuditor.audit(rawHyp, ctx)
            assertFalse(hypReport.isSoundAndClosed)
            assertFalse(hypReport.containsSorry)
            assertEquals(1, hypReport.undischargedHypotheses.size)
        }
    }
}
