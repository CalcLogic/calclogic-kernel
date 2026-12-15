package org.calclogic.kernel.tactic

import org.calclogic.kernel.lambdacalculo.App
import org.calclogic.kernel.lambdacalculo.Const
import org.calclogic.kernel.lambdacalculo.Term
import org.calclogic.kernel.lambdacalculo.Var
import org.calclogic.kernel.parse.CombUtilities
import org.calclogic.kernel.spi.InMemoryTheoryContext
import org.calclogic.kernel.spi.KernelContextHolder
import org.calclogic.kernel.spi.TheoremRef
import org.junit.jupiter.api.AfterEach
import org.junit.jupiter.api.Assertions.assertEquals
import org.junit.jupiter.api.Assertions.assertFalse
import org.junit.jupiter.api.Assertions.assertTrue
import org.junit.jupiter.api.BeforeEach
import org.junit.jupiter.api.Test

class AutoTacticTest {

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
    fun autoClosesImplicationReflexivity() {
        val p = Var(112)
        val goalTerm = truthEq(imp(p, p))

        val session = ProofSession(Goal(goalTerm.toString()), ctx)
        assertTrue(session.apply(Tactics.auto()))
        assertTrue(session.isComplete)
        assertFalse(session.containsSorry)

        val proof = session.buildProof()
        assertFalse(proof.containsAnyHypothesis())
        assertEquals(goalTerm.traducBD(), proof.type().abstractEq(null).traducBD())
    }

    @Test
    fun autoAppliesTheoremThenAssumptionFromLocalHypothesis() {
        val p = Var(112)
        val q = Var(113)
        val rawStmt = App(App(Const(0, "=", "x0->x0->p"), Const(-1, "T", "p")), imp(p, q))
        val freeVars = rawStmt.stFreeVars()
        ctx.registerTheorem(
            TheoremRef(
                number = "T.1",
                combinatorStatement = rawStmt.abstractEq(null).traducBD().toString(),
                variables = ";$freeVars",
                isAxiom = true,
                theoryId = 1
            )
        )

        val goalTerm = truthEq(q)
        val session = ProofSession(
            Goal(goalTerm.toString(), localHypotheses = listOf(truthEq(p).toString())),
            ctx
        )
        assertTrue(session.apply(Tactics.auto()))
        assertTrue(session.isComplete)
        assertFalse(session.containsSorry)
        assertEquals(0, session.openGoals.size)
    }

    @Test
    fun autoFailsFastOnUnprovableGoal() {
        val q = Var(113)
        val goalTerm = truthEq(q)

        val session = ProofSession(Goal(goalTerm.toString()), ctx)
        val start = System.nanoTime()
        val applied = session.apply(Tactics.auto())
        val elapsedMs = (System.nanoTime() - start) / 1_000_000L

        assertFalse(applied)
        assertFalse(session.isComplete)
        assertTrue(elapsedMs < 5_000L, "auto took too long to fail: ${elapsedMs}ms")
    }

    @Test
    fun autoSweepOverCoreTruthJudgments() {
        val sweepCtx = InMemoryTheoryContext(includeCoreDefaults = true)
        KernelContextHolder.withContext(sweepCtx) {
            var total = 0
            var closed = 0
            var failed = 0
            var maxMs = 0L
            for (ref in sweepCtx.theorems.findAllProved(null)) {
                val axTerm = CombUtilities.getTerm("A^{${ref.combinatorStatement}}", "lcf", sweepCtx.symbols) ?: continue
                val stmtType = axTerm.type() ?: continue
                if (!(stmtType is App && stmtType.p is App && (stmtType.p as App).q.containT())) continue

                total++
                val session = ProofSession(Goal(stmtType.toString()), sweepCtx)
                val start = System.nanoTime()
                val applied = session.apply(Tactics.auto())
                val elapsedMs = (System.nanoTime() - start) / 1_000_000L
                maxMs = maxOf(maxMs, elapsedMs)
                if (applied && session.isComplete) {
                    val proof = session.buildProof()
                    assertFalse(proof.containsAnyHypothesis())
                    closed++
                } else {
                    failed++
                }
            }
            println("AUTO_SWEEP total=$total closed=$closed failed=$failed maxMs=$maxMs")
        }
    }
}
