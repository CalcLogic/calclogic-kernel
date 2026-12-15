package org.calclogic.kernel.tactic

import org.calclogic.kernel.lambdacalculo.App
import org.calclogic.kernel.lambdacalculo.Const
import org.calclogic.kernel.lambdacalculo.Term
import org.calclogic.kernel.lambdacalculo.TypedH
import org.calclogic.kernel.lambdacalculo.Var
import org.calclogic.kernel.parse.CombUtilities
import org.calclogic.kernel.spi.InMemoryTheoryContext
import org.calclogic.kernel.spi.KernelContextHolder
import org.calclogic.kernel.spi.SymbolDef
import org.calclogic.kernel.tactic.Tactics.andThen
import org.calclogic.kernel.tactic.Tactics.orElse
import org.junit.jupiter.api.AfterEach
import org.junit.jupiter.api.Assertions.assertEquals
import org.junit.jupiter.api.Assertions.assertFalse
import org.junit.jupiter.api.Assertions.assertTrue
import org.junit.jupiter.api.BeforeEach
import org.junit.jupiter.api.Test

/**
 * Unit tests for the `congr` (structural congruence) LCF tactic across its three goal forms,
 * depth limiting, bottom-up TCB reconstruction, and failure modes.
 */
class CongrTacticTest {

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

    private fun eq(l: Term, r: Term): Term =
        App(App(Const(0, "=", "x0->x0->p"), r), l).abstractEq(null)

    private fun truth(body: Term): Term =
        App(App(Const(0, "=", "x0->x0->p"), Const(-1, "T", "p")), body).abstractEq(null)

    private fun and(a: Term, b: Term): Term = App(App(Const(5, "c_{5}", "p->p->p"), b), a)

    private fun imp(a: Term, b: Term): Term = App(App(Const(2, "c_{2}", "p->p->p"), b), a)

    private fun equiv(a: Term, b: Term): Term = App(App(Const(1, "c_{1}", "p->p->p"), b), a)

    private fun parse(s: String): Term = CombUtilities.getTerm(s, "lcf", ctx.symbols)!!

    @Test
    fun `closes identical sides with zero subgoals`() {
        val p = Var(112)
        val x = Var(97)

        val s1 = ProofSession(Goal(eq(p, p).toString()), ctx)
        assertTrue(s1.apply(Tactics.congr()))
        assertTrue(s1.isComplete)
        assertEquals(0, s1.openGoals.size)

        val s2 = ProofSession(Goal(truth(equiv(p, p)).toString()), ctx)
        assertTrue(s2.apply(Tactics.congr()))
        assertTrue(s2.isComplete)
        assertEquals(0, s2.openGoals.size)

        val termEq = App(App(Const(15, "c_{15}", "t->t->p"), x), x)
        val s3 = ProofSession(Goal(truth(termEq).toString()), ctx)
        assertTrue(s3.apply(Tactics.congr()))
        assertTrue(s3.isComplete)
        assertEquals(0, s3.openGoals.size)
    }

    @Test
    fun `decomposes binary congruence skipping identical subtree`() {
        val p = Var(112); val p2 = Var(113); val q = Var(114)
        val goalTerm = eq(and(p, q), and(p2, q))

        val session = ProofSession(Goal(goalTerm.toString()), ctx)
        assertTrue(session.apply(Tactics.congr()))
        assertEquals(1, session.openGoals.size)
        assertEquals(eq(p, p2).toString(), session.openGoals[0].targetStatement)
    }

    @Test
    fun `decomposes nested implication congruence into two subgoals`() {
        val p = Var(112); val q = Var(113); val r = Var(114)
        val p2 = Var(115); val q2 = Var(116)
        val goalTerm = eq(imp(and(p, q), r), imp(and(p2, q2), r))

        val session = ProofSession(Goal(goalTerm.toString()), ctx)
        assertTrue(session.apply(Tactics.congr()))
        assertEquals(2, session.openGoals.size)
        assertEquals(eq(p, p2).toString(), session.openGoals[0].targetStatement)
        assertEquals(eq(q, q2).toString(), session.openGoals[1].targetStatement)
    }

    @Test
    fun `form B equivalence congruence produces leaf subgoal and bridges back`() {
        val p = Var(112); val p2 = Var(113); val q = Var(114)
        val goalTerm = truth(equiv(and(p, q), and(p2, q)))

        val result = Tactics.congr().apply(Goal(goalTerm.toString()), ctx)
        assertTrue(result is TacticResult.Success, "congr on [(p ∧ q ≡ p' ∧ q) = T] must succeed")
        val success = result as TacticResult.Success<Term>
        assertEquals(1, success.subgoals.size)
        assertEquals(eq(p, p2).toString(), success.subgoals[0].targetStatement)

        val leafProof = TypedH(App(App(Const(0, "=", "x0->x0->p"), p2), p).abstractEq(null), "H1")
        val bridged = success.validate(listOf(leafProof))
        assertEquals(goalTerm.traducBD().toString(), bridged.type()?.traducBD()?.toString())
    }

    @Test
    fun `form C term equality congruence with custom function symbol`() {
        ctx.registerSymbol(SymbolDef(2000, "t->t->t", "f", 2, false, theoryId = 1))
        val x = Var(97); val x2 = Var(98); val y = Var(99)
        val f = Const(2000, "c_{2000}", "t->t->t")
        val l = App(App(f, y), x)   // f x y
        val r = App(App(f, y), x2)  // f x' y
        val termEq = App(App(Const(15, "c_{15}", "t->t->p"), r), l)
        val goalTerm = truth(termEq)

        val result = Tactics.congr().apply(Goal(goalTerm.toString()), ctx)
        assertTrue(result is TacticResult.Success, "congr on [(f x y =_{15} f x' y) = T] must succeed")
        val success = result as TacticResult.Success<Term>
        assertEquals(1, success.subgoals.size)
        assertEquals(eq(x, x2).toString(), success.subgoals[0].targetStatement)

        val leafProof = TypedH(App(App(Const(0, "=", "x0->x0->p"), x2), x).abstractEq(null), "H1")
        val bridged = success.validate(listOf(leafProof))
        assertEquals(goalTerm.traducBD().toString(), bridged.type()?.traducBD()?.toString())
    }

    @Test
    fun `composes with andThen and assumption orElse rfl`() {
        val p = Var(112); val p2 = Var(113); val q = Var(114)
        val goalTerm = eq(and(p, q), and(p2, q))
        val hyp = eq(p, p2).toString()

        val compound = Tactics.congr().andThen(Tactics.assumption().orElse(Tactics.rfl()))
        val result = compound.apply(Goal(goalTerm.toString(), localHypotheses = listOf(hyp)), ctx)
        assertTrue(result is TacticResult.Success)
        val success = result as TacticResult.Success<Term>
        assertEquals(0, success.subgoals.size)
        val proof = success.validate(emptyList())
        assertEquals(goalTerm.traducBD().toString(), proof.type()?.traducBD()?.toString())
    }

    @Test
    fun `builds fully certified proof via intro congr directEquivalence assumption`() {
        val p = Var(112); val p2 = Var(113); val q = Var(114)
        val consequent = equiv(and(p, q), and(p2, q))  // (p ∧ q) ≡ (p' ∧ q)
        val antecedent = equiv(p, p2)                  // (p ≡ p')
        val goalTerm = truth(imp(antecedent, consequent))

        val session = ProofSession(Goal(goalTerm.toString()), ctx)
        val tactic = Tactics.intro()
            .andThen(Tactics.congr().andThen(Tactics.directEquivalence().andThen(Tactics.assumption())))
        assertTrue(session.apply(tactic))
        assertTrue(session.isComplete)

        val proof = session.buildProof()
        assertFalse(proof.containsAnyHypothesis())

        val report = ProofAuditor.audit(proof, ctx)
        assertTrue(report.isSoundAndClosed, report.toHumanSummary())
        assertTrue(report.isStrictlyCertified, report.toHumanSummary())
    }

    @Test
    fun `fails on non-equality goal`() {
        val p = Var(112); val q = Var(113)
        val goalTerm = truth(imp(p, q))
        val session = ProofSession(Goal(goalTerm.toString()), ctx)
        assertFalse(session.apply(Tactics.congr()))
        assertTrue(session.snapshot().lastError!!.contains("congr requires an equality goal"))
    }

    @Test
    fun `fails on mismatched head symbols`() {
        val p = Var(112); val q = Var(113); val p2 = Var(115); val q2 = Var(116)
        val goalTerm = eq(and(p, q), App(App(Const(4, "c_{4}", "p->p->p"), q2), p2))
        val session = ProofSession(Goal(goalTerm.toString()), ctx)
        assertFalse(session.apply(Tactics.congr()))
        assertTrue(session.snapshot().lastError!!.contains("head symbols or arities do not match"))
    }

    @Test
    fun `fails on irreducible variables`() {
        val p = Var(112); val q = Var(113)
        val goalTerm = eq(p, q)
        val session = ProofSession(Goal(goalTerm.toString()), ctx)
        assertFalse(session.apply(Tactics.congr()))
        assertTrue(session.snapshot().lastError!!.contains("cannot decompose goal"))
    }

    @Test
    fun `respects maxDepth limit`() {
        val p = Var(112); val q = Var(113); val s = Var(114)
        val p2 = Var(115); val q2 = Var(116)
        val goalTerm = eq(and(and(p, q), s), and(and(p2, q2), s))

        val deep = ProofSession(Goal(goalTerm.toString()), ctx)
        assertTrue(deep.apply(Tactics.congr(maxDepth = 8)))
        assertEquals(2, deep.openGoals.size)

        val shallow = ProofSession(Goal(goalTerm.toString()), ctx)
        assertTrue(shallow.apply(Tactics.congr(maxDepth = 1)))
        assertEquals(1, shallow.openGoals.size)
        assertEquals(eq(and(p, q), and(p2, q2)).toString(), shallow.openGoals[0].targetStatement)
    }

    @Test
    fun `parses goal statements through CombUtilities`() {
        val p = Var(112); val p2 = Var(113); val q = Var(114)
        val goalTerm = eq(and(p, q), and(p2, q))
        assertTrue(parse(goalTerm.toString()).isEquality())
    }
}
