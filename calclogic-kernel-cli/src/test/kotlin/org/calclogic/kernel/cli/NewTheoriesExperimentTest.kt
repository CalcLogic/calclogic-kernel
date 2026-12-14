package org.calclogic.kernel.cli

import org.calclogic.kernel.lambdacalculo.App
import org.calclogic.kernel.lambdacalculo.Bracket
import org.calclogic.kernel.lambdacalculo.Const
import org.calclogic.kernel.lambdacalculo.Sust
import org.calclogic.kernel.lambdacalculo.Term
import org.calclogic.kernel.lambdacalculo.TypedApp
import org.calclogic.kernel.lambdacalculo.TypedD
import org.calclogic.kernel.lambdacalculo.TypedH
import org.calclogic.kernel.lambdacalculo.TypedI
import org.calclogic.kernel.lambdacalculo.TypedL
import org.calclogic.kernel.lambdacalculo.TypedS
import org.calclogic.kernel.lambdacalculo.Var
import org.calclogic.kernel.parse.CombUtilities
import org.calclogic.kernel.spi.InMemoryTheoryContext
import org.calclogic.kernel.spi.KernelContextHolder
import org.calclogic.kernel.spi.SymbolDef
import org.calclogic.kernel.spi.TheoremRef
import org.calclogic.kernel.tactic.Goal
import org.calclogic.kernel.tactic.ProofSession
import org.calclogic.kernel.tactic.RewriteEngine
import org.calclogic.kernel.tactic.Tactics
import org.calclogic.kernel.tactic.Tactics.andThen
import org.junit.jupiter.api.Assertions.assertEquals
import org.junit.jupiter.api.Assertions.assertFalse
import org.junit.jupiter.api.Assertions.assertTrue
import org.junit.jupiter.api.Test

/**
 * Priority 3 experiment: encodes 4 new mathematical/CS theories in CalcLogic's decoupled kernel
 * (Real Analysis, Hoare Logic / Weakest Precondition, Linear Algebra, and Category Theory)
 * and constructs real, TCB-verified derivation trees in each theory.
 */
class NewTheoriesExperimentTest {

    private fun outerVars(axiom: Term): ArrayList<Var> {
        val vars = ArrayList<Var>()
        var cur: Term = (axiom.type() as App).q
        while (cur is Bracket) {
            vars.add(cur.x)
            cur = cur.t
        }
        return vars
    }

    private fun buildExtendedContext(): InMemoryTheoryContext {
        val ctx = InMemoryTheoryContext(includeCoreDefaults = true)

        // Algebraic base: Predicate Logic (1) -> Ring Theory (85) -> Field Theory (87)
        ctx.hierarchy.addInclusion(1, 85)
        ctx.hierarchy.addInclusion(85, 87)
        ctx.registerSymbol(SymbolDef(86, "t->t->t", "+", 2, true, 3, 6, "%(aa2) %(op) %(a1)", 85))
        ctx.registerSymbol(SymbolDef(88, "t->t->t", "*", 2, true, 0, 7, "%(aa2) %(op) %(a1)", 85))
        ctx.registerSymbol(SymbolDef(89, "t", "0", 0, false, 3, 3, "%(op)", 85))
        ctx.registerSymbol(SymbolDef(90, "t", "1", 0, false, 3, 3, "%(op)", 85))
        ctx.registerSymbol(SymbolDef(91, "t->t", "-", 1, false, 3, 10, "%(op) %(a1)", 85))

        // 1. Real Analysis (201), extends Field Theory (87)
        ctx.hierarchy.addInclusion(87, 201)
        ctx.registerSymbol(SymbolDef(2001, "t->t", "|\\cdot|", 1, false, 3, 9, "|%(na1)|", 201))
        ctx.registerSymbol(SymbolDef(2002, "t->t->p", "\\leq", 2, true, 3, 4, "%(a2) %(op) %(a1)", 201))
        ctx.registerSymbol(SymbolDef(2003, "t->t->p", "<", 2, true, 3, 4, "%(a2) %(op) %(a1)", 201))

        // 2. Hoare Logic / Weakest Precondition (202), extends Predicate Logic (1)
        ctx.hierarchy.addInclusion(1, 202)
        ctx.registerSymbol(SymbolDef(2101, "p->t->p", "wp", 2, false, 3, 9, "\\text{wp}(%(na2), %(na1))", 202))
        ctx.registerSymbol(SymbolDef(2102, "t->t->t", ";", 2, true, 3, 6, "%(a2) %(op) %(a1)", 202))
        ctx.registerSymbol(SymbolDef(2103, "t", "\\mathbf{skip}", 0, false, 3, 3, "%(op)", 202))
        ctx.registerSymbol(SymbolDef(2104, "t", "\\mathbf{abort}", 0, false, 3, 3, "%(op)", 202))
        ctx.registerSymbol(SymbolDef(2106, "p->t->t", "\\mathbf{while}", 2, false, 3, 8, "\\mathbf{while}~%(na2)~\\mathbf{do}~%(na1)", 202))

        // 3. Linear Algebra (203), extends Field Theory (87)
        ctx.hierarchy.addInclusion(87, 203)
        ctx.registerSymbol(SymbolDef(2201, "t->t->t", "\\oplus", 2, true, 3, 6, "%(a2) %(op) %(a1)", 203))
        ctx.registerSymbol(SymbolDef(2202, "t->t->t", "\\odot", 2, true, 3, 7, "%(a2) %(op) %(a1)", 203))
        ctx.registerSymbol(SymbolDef(2203, "t", "\\vec{0}", 0, false, 3, 3, "%(op)", 203))

        // 4. Category Theory (204), extends Predicate Logic (1)
        ctx.hierarchy.addInclusion(1, 204)
        ctx.registerSymbol(SymbolDef(2301, "t->t->t", "\\circ", 2, true, 3, 7, "%(a2) %(op) %(a1)", 204))
        ctx.registerSymbol(SymbolDef(2302, "t->t", "\\mathrm{id}", 1, false, 3, 9, "\\mathrm{id}_{%(na1)}", 204))
        ctx.registerSymbol(SymbolDef(2303, "t->t", "\\mathrm{dom}", 1, false, 3, 9, "\\mathrm{dom}(%(na1))", 204))
        ctx.registerSymbol(SymbolDef(2304, "t->t", "\\mathrm{cod}", 1, false, 3, 9, "\\mathrm{cod}(%(na1))", 204))

        return ctx
    }

    @Test
    fun realAnalysisDerivesAbsNegZeroAndAbsZeroPlusX() {
        val ctx = buildExtendedContext()
        assertEquals(setOf(201, 87, 85, 1), ctx.hierarchy.visibleTheoryIds(201))

        KernelContextHolder.withContext(ctx) {
            val x = Var(120)
            val zero = Const(89, "c_{89}", "t")
            val neg = Const(91, "c_{91}", "t->t")
            val abs = Const(2001, "c_{2001}", "t->t")

            // AN.2: |-x| = |x|
            val eqAn2 = App(App(Const(0, "=", "x0->x0->p"), App(abs, x)), App(abs, App(neg, x))).abstractEq(null)
            val axAn2 = CombUtilities.getTerm("A^{${eqAn2.traducBD()}}", "u", ctx.symbols)!!

            // AN.3: |0| = 0
            val eqAn3 = App(App(Const(0, "=", "x0->x0->p"), zero), App(abs, zero)).abstractEq(null)
            val axAn3 = CombUtilities.getTerm("A^{${eqAn3.traducBD()}}", "u", ctx.symbols)!!

            // Prove AN.T2: |-0| = 0 by instantiating AN.2[x := 0] and chaining with AN.3
            val instAn2 = TypedApp(TypedI(Sust(outerVars(axAn2), arrayListOf<Term>(zero))), axAn2)
            val proofAnT2 = TypedApp(instAn2, axAn3)

            val expected = App(App(Const(0, "=", "x0->x0->p"), zero), App(abs, App(neg, zero))).abstractEq(null)
            assertEquals(expected.traducBD(), proofAnT2.type().traducBD())
            assertFalse(proofAnT2.containsAnyHypothesis())
        }
    }

    @Test
    fun hoareLogicDerivesSkipSequentialCompositionIdentityLaws() {
        val ctx = buildExtendedContext()
        assertEquals(setOf(202, 1), ctx.hierarchy.visibleTheoryIds(202))

        KernelContextHolder.withContext(ctx) {
            val s = Var(115) // S : t
            val s1 = Var(116) // S1 : t
            val s2 = Var(117) // S2 : t
            val q = Var(113) // Q : p
            val z = Var(122)
            val wp = Const(2101, "c_{2101}", "p->t->p")
            val seq = Const(2102, "c_{2102}", "t->t->t")
            val skip = Const(2103, "c_{2103}", "t")

            // WP.1: wp(skip, Q) = Q
            val wpSkipQ = App(App(wp, q), skip)
            val eqWp1 = App(App(Const(0, "=", "x0->x0->p"), q), wpSkipQ).abstractEq(null)
            val axWp1 = CombUtilities.getTerm("A^{${eqWp1.traducBD()}}", "u", ctx.symbols)!!

            // WP.3: wp(S1 ; S2, Q) = wp(S1, wp(S2, Q))
            val wpSeqLhs = App(App(wp, q), App(App(seq, s2), s1))
            val wpSeqRhs = App(App(wp, App(App(wp, q), s2)), s1)
            val eqWp3 = App(App(Const(0, "=", "x0->x0->p"), wpSeqRhs), wpSeqLhs).abstractEq(null)
            val axWp3 = CombUtilities.getTerm("A^{${eqWp3.traducBD()}}", "u", ctx.symbols)!!

            // Prove WP.T1: wp(skip ; S, Q) = wp(S, Q)
            // Note: curried application is ((c_{2101} Q) S) = c_{2101} Q S
            val wp3Vars = outerVars(axWp3)
            val wp3BodyLhs = (axWp3.type() as App).q.body() as App // App(App(wp, q), App(App(seq, s2), s1))
            val qActual = (wp3BodyLhs.p as App).q as Var
            val seqApp = wp3BodyLhs.q as App
            val s2Actual = (seqApp.p as App).q as Var
            val s1Actual = seqApp.q as Var

            val substT1 = ArrayList<Term>()
            for (v in wp3Vars) {
                when (v.indice) {
                    s1Actual.indice -> substT1.add(CombUtilities.getTerm("c_{2103}", "u", ctx.symbols)!!)
                    s2Actual.indice -> substT1.add(s2Actual)
                    qActual.indice -> substT1.add(qActual)
                    else -> substT1.add(v)
                }
            }
            val step1 = TypedApp(TypedI(Sust(wp3Vars, substT1)), axWp3)
            val wpSQ = CombUtilities.getTerm("c_{2101} x_{${qActual.indice}} x_{${s2Actual.indice}}", "u", ctx.symbols)!!
            val step2 = TypedApp(TypedI(Sust(outerVars(axWp1), arrayListOf(wpSQ))), axWp1)
            val proofWpT1 = TypedApp(step1, step2)

            assertEquals(
                App(App(Const(0, "=", "x0->x0->p"), wpSQ), CombUtilities.getTerm("c_{2101} x_{${qActual.indice}} (c_{2102} x_{${s2Actual.indice}} c_{2103})", "u", ctx.symbols)!!).abstractEq(null).traducBD(),
                proofWpT1.type().traducBD()
            )
            assertFalse(proofWpT1.containsAnyHypothesis())

            // Prove WP.T2: wp(S ; skip, Q) = wp(S, Q) using Leibniz E^z := wp(S, z) on WP.1!
            val substT2 = ArrayList<Term>()
            for (v in wp3Vars) {
                when (v.indice) {
                    s1Actual.indice -> substT2.add(s1Actual)
                    s2Actual.indice -> substT2.add(CombUtilities.getTerm("c_{2103}", "u", ctx.symbols)!!)
                    qActual.indice -> substT2.add(qActual)
                    else -> substT2.add(v)
                }
            }
            val stepT2a = TypedApp(TypedI(Sust(wp3Vars, substT2)), axWp3)
            val leibT2 = CombUtilities.getTerm("L^{\\lambda x_{122}. c_{2101} x_{122} x_{${s1Actual.indice}}}", "u", ctx.symbols)!!
            val stepT2b = TypedApp(leibT2, TypedApp(TypedI(Sust(outerVars(axWp1), arrayListOf<Term>(qActual))), axWp1))
            val proofWpT2 = TypedApp(stepT2a, stepT2b)
            assertFalse(proofWpT2.containsAnyHypothesis())
            assertEquals(
                App(
                    App(Const(0, "=", "x0->x0->p"), CombUtilities.getTerm("c_{2101} x_{${qActual.indice}} x_{${s1Actual.indice}}", "u", ctx.symbols)!!),
                    CombUtilities.getTerm("c_{2101} x_{${qActual.indice}} (c_{2102} c_{2103} x_{${s1Actual.indice}})", "u", ctx.symbols)!!
                ).abstractEq(null).traducBD(),
                proofWpT2.type().traducBD()
            )
        }
    }

    @Test
    fun linearAlgebraDerivesScalarDistributivityWithZeroVector() {
        val ctx = buildExtendedContext()
        assertEquals(setOf(203, 87, 85, 1), ctx.hierarchy.visibleTheoryIds(203))

        KernelContextHolder.withContext(ctx) {
            val a = Var(97)
            val u = Var(117)
            val z = Var(122)
            val vAdd = Const(2201, "c_{2201}", "t->t->t")
            val sMul = Const(2202, "c_{2202}", "t->t->t")
            val zeroVec = Const(2203, "c_{2203}", "t")

            // LA.2: u ⊕ 0_v = u
            val eqLa2 = App(App(Const(0, "=", "x0->x0->p"), u), App(App(vAdd, zeroVec), u)).abstractEq(null)
            val axLa2 = CombUtilities.getTerm("A^{${eqLa2.traducBD()}}", "u", ctx.symbols)!!

            // Prove LA.T2: a ⊙ (u ⊕ 0_v) = a ⊙ u via Leibniz E^z := a ⊙ z
            val uActual = outerVars(axLa2)[0]
            val leib = CombUtilities.getTerm("L^{\\lambda x_{122}. c_{2202} x_{122} x_{97}}", "u", ctx.symbols)!!
            val proofLaT2 = TypedApp(leib, axLa2)

            val expected = App(
                App(Const(0, "=", "x0->x0->p"), App(App(sMul, uActual), a)),
                App(App(sMul, App(App(vAdd, zeroVec), uActual)), a)
            ).abstractEq(null)
            assertEquals(expected.traducBD(), proofLaT2.type().traducBD())
        }
    }

    @Test
    fun categoryTheoryDerivesIdempotenceOfIdentityMorphism() {
        val ctx = buildExtendedContext()
        assertEquals(setOf(204, 1), ctx.hierarchy.visibleTheoryIds(204))

        KernelContextHolder.withContext(ctx) {
            val f = Var(102)
            val a = Var(97)
            val z = Var(122)
            val comp = Const(2301, "c_{2301}", "t->t->t")
            val idOp = Const(2302, "c_{2302}", "t->t")
            val domOp = Const(2303, "c_{2303}", "t->t")

            // CT.2: f ∘ id(dom(f)) = f
            val eqCt2 = App(App(Const(0, "=", "x0->x0->p"), f), App(App(comp, App(idOp, App(domOp, f))), f)).abstractEq(null)
            val axCt2 = CombUtilities.getTerm("A^{${eqCt2.traducBD()}}", "u", ctx.symbols)!!

            // CT.4: dom(id(A)) = A
            val eqCt4 = App(App(Const(0, "=", "x0->x0->p"), a), App(domOp, App(idOp, a))).abstractEq(null)
            val axCt4 = CombUtilities.getTerm("A^{${eqCt4.traducBD()}}", "u", ctx.symbols)!!

            // Prove CT.T1: id(A) ∘ id(A) = id(A) via CombUtilities (full TCB parser + type checker)
            val aIdx = outerVars(axCt4)[0].indice
            val fIdx = outerVars(axCt2)[0].indice
            val proofStr =
                "(L^{\\lambda x_{122}. c_{2301} (c_{2302} x_{122}) (c_{2302} x_{$aIdx})} (S A^{${eqCt4.traducBD()}})) " +
                "(I^{[x_{$fIdx} := (c_{2302} x_{$aIdx})]} A^{${eqCt2.traducBD()}})"
            val proofCtT1 = CombUtilities.getTerm(proofStr, "u", ctx.symbols)!!

            val expected = App(
                App(Const(0, "=", "x0->x0->p"), App(idOp, Var(aIdx))),
                App(App(comp, App(idOp, Var(aIdx))), App(idOp, Var(aIdx)))
            ).abstractEq(null)
            assertEquals(expected.traducBD(), proofCtT1.type().traducBD())
            assertFalse(proofCtT1.containsAnyHypothesis())
        }
    }

    @Test
    fun hoareTripleForSkipProvedWithMultiSortedTypesRwAndDeduction() {
        val ctx = InMemoryTheoryContext(includeCoreDefaults = true)
        ctx.hierarchy.addInclusion(1, 202)
        // True multi-sorted Hoare Logic: Prog vs p! Curried: App(App(wp, Q:p), S:Prog) : p
        ctx.registerSymbol(SymbolDef(3201, "p->Prog->p", "wp", 2, false, 3, 9, "\\text{wp}(%(na2), %(na1))", 202))
        ctx.registerSymbol(SymbolDef(3202, "Prog", "\\mathbf{skip}", 0, false, 3, 3, "%(op)", 202))
        ctx.registerSymbol(SymbolDef(3203, "p->Prog->p->p", "\\{\\cdot\\}\\cdot\\{\\cdot\\}", 3, false, 3, 8, "\\{%(na3)\\}~%(na2)~\\{%(na1)\\}", 202))

        KernelContextHolder.withContext(ctx) {
            val q = Var(113)
            val p = Var(112)
            val s = Var(116)
            val wp = Const(3201, "c_{3201}", "p->Prog->p")
            val skip = Const(3202, "c_{3202}", "Prog")
            val triple = Const(3203, "c_{3203}", "p->Prog->p->p")
            val imp = Const(2, "c_{2}", "p->p->p")

            // WP.1: wp(skip, Q) = Q
            val eqWp1 = App(App(Const(0, "=", "x0->x0->p"), q), App(App(wp, q), skip)).abstractEq(null)
            val axWp1 = CombUtilities.getTerm("A^{${eqWp1.traducBD()}}", "u", ctx.symbols)!!

            // WP.5: {P} S {Q} = (P => wp(S, Q))
            val tripleTerm = App(App(App(triple, q), s), p)
            val impWpTerm = App(App(imp, App(App(wp, q), s)), p)
            val eqWp5 = App(App(Const(0, "=", "x0->x0->p"), impWpTerm), tripleTerm).abstractEq(null)
            val axWp5 = CombUtilities.getTerm("A^{${eqWp5.traducBD()}}", "u", ctx.symbols)!!

            // Goal: [{Q} skip {Q} = T]
            val goalBody = App(App(App(triple, q), skip), q)
            val goalTerm = App(App(Const(0, "=", "x0->x0->p"), Const(-1, "T", "p")), goalBody).abstractEq(null)

            // Prove {Q} skip {Q} via: rw [WP.5] ; rw [WP.1] ; intro (DE) ; assumption!
            val session = ProofSession(Goal(goalTerm.toString(), theoryId = 202), ctx)
            assertTrue(session.apply(RewriteEngine.rw(axWp5)))
            assertTrue(session.apply(RewriteEngine.rw(axWp1)))
            assertTrue(session.apply(Tactics.intro().andThen(Tactics.assumption())))
            assertTrue(session.isComplete)

            val proof = session.buildProof()
            assertFalse(proof.containsAnyHypothesis())
            assertEquals(goalTerm.traducBD(), proof.type().traducBD())
        }
    }

    @Test
    fun multiSortedLinearAlgebraSimplifiesUnitScalarAndZeroVectorInOneSimpCall() {
        val ctx = InMemoryTheoryContext(includeCoreDefaults = true)
        ctx.hierarchy.addInclusion(1, 203)
        // True multi-sorted Linear Algebra: Scalar vs Vec!
        ctx.registerSymbol(SymbolDef(3301, "Vec->Vec->Vec", "\\oplus", 2, true, 3, 6, "%(a2) %(op) %(a1)", 203))
        ctx.registerSymbol(SymbolDef(3302, "Vec->Scalar->Vec", "\\odot", 2, true, 3, 7, "%(a2) %(op) %(a1)", 203))
        ctx.registerSymbol(SymbolDef(3303, "Vec", "\\vec{0}", 0, false, 3, 3, "%(op)", 203))
        ctx.registerSymbol(SymbolDef(3304, "Scalar", "1", 0, false, 3, 3, "%(op)", 203))

        KernelContextHolder.withContext(ctx) {
            val u = Var(116)
            val vAdd = Const(3301, "c_{3301}", "Vec->Vec->Vec")
            val sMul = Const(3302, "c_{3302}", "Vec->Scalar->Vec")
            val zeroVec = Const(3303, "c_{3303}", "Vec")
            val oneScalar = Const(3304, "c_{3304}", "Scalar")

            // LA.2: u ⊕ 0_v = u
            val eqLa2 = App(App(Const(0, "=", "x0->x0->p"), u), App(App(vAdd, zeroVec), u)).abstractEq(null)
            val axLa2 = CombUtilities.getTerm("A^{${eqLa2.traducBD()}}", "u", ctx.symbols)!!

            // LA.3: 1 ⊙ u = u
            val eqLa3 = App(App(Const(0, "=", "x0->x0->p"), u), App(App(sMul, u), oneScalar)).abstractEq(null)
            val axLa3 = CombUtilities.getTerm("A^{${eqLa3.traducBD()}}", "u", ctx.symbols)!!

            // Goal: 1 ⊙ (u ⊕ 0_v) = u  -> solved automatically by simp([LA.2, LA.3])!
            val goalLhs = App(App(sMul, App(App(vAdd, zeroVec), u)), oneScalar)
            val goalTerm = App(App(Const(0, "=", "x0->x0->p"), u), goalLhs).abstractEq(null)

            val session = ProofSession(Goal(goalTerm.toString(), theoryId = 203), ctx)
            assertTrue(session.apply(RewriteEngine.simp(listOf(axLa2, axLa3))))
            assertTrue(session.isComplete)
            val proof = session.buildProof()
            assertFalse(proof.containsAnyHypothesis())
            assertEquals(goalTerm.traducBD(), proof.type().traducBD())
        }
    }
}
