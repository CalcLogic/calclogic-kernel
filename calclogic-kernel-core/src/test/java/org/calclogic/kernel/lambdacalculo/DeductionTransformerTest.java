package org.calclogic.kernel.lambdacalculo;

import java.util.ArrayList;
import org.calclogic.kernel.parse.CombUtilities;
import org.calclogic.kernel.spi.InMemoryTheoryContext;
import org.calclogic.kernel.spi.KernelContextHolder;
import org.calclogic.kernel.spi.SymbolDef;
import org.junit.jupiter.api.AfterEach;
import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.*;

/**
 * JUnit 5 tests for the decoupled Deduction Metatheorem (DE) kernel using InMemoryTheoryContext
 * (zero Spring/Hibernate/PostgreSQL dependencies).
 */
class DeductionTransformerTest {

    private InMemoryTheoryContext ctx;

    @BeforeEach
    void setUp() {
        ctx = new InMemoryTheoryContext();
        ctx.registerSymbol(new SymbolDef(20, "p->p", "P", 1));
        ctx.registerSymbol(new SymbolDef(21, "p->p", "Q", 1));
        ctx.registerSymbol(new SymbolDef(22, "p->p->p", "R", 2));
        ctx.registerSymbol(new SymbolDef(61, "(p->p)->p", "\\forall", 1));
        KernelContextHolder.set(ctx);
    }

    @AfterEach
    void tearDown() {
        KernelContextHolder.clear();
    }

    private final DeductionTransformer.AxiomProvider axioms = new DeductionTransformer.AxiomProvider() {
        @Override
        public Term getAxiom(String combExpr) throws TypeVerificationException {
            Term comb = CombUtilities.getTerm(combExpr, null, ctx.getSymbols());
            if (comb == null) {
                throw new TypeVerificationException();
            }
            return new TypedA(comb, "", "", combExpr);
        }

        @Override
        public Term makeM3(Term proof) throws TypeVerificationException {
            Term axTrue = getAxiom(DeductionTransformer.AX_TRUE);
            Term symTrue = new TypedApp(new TypedS(axTrue.type()), axTrue);
            return new TypedApp(proof, symTrue);
        }
    };

    private Term parseComb(String comb) {
        Term t = CombUtilities.getTerm(comb, null, ctx.getSymbols());
        assertNotNull(t, "Failed to parse combinator: " + comb);
        return t;
    }

    private Term makeAxiom(Term eq, String name) {
        String combStr = eq.traducBD().toString();
        Term parsedComb = parseComb(combStr);
        String freeVars = eq.freeVarsFromAbstractedEq();
        String boundVars = eq.getBoundVarsComma();
        String vars = (boundVars != null ? boundVars : "") + ";" + (freeVars != null ? freeVars : "");
        if (";".equals(vars)) vars = "";
        return new TypedA(parsedComb, vars, name, combStr);
    }

    private static Term makeTruthEq(Term body) {
        return new App(new App(new Const(0, "=", "x0->x0->p"), new Const(-1, "T", "p")), body).abstractEq(null);
    }

    private static Term makeEq(Term lhs, Term rhs) {
        return new App(new App(new Const(0, "=", "x0->x0->p"), rhs), lhs).abstractEq(null);
    }

    private static Term imp(Term p, Term q) {
        return new App(new App(new Const(2, "c_{2}", "p->p->p"), q), p);
    }

    private static Term eqv(Term p, Term q) {
        return new App(new App(new Const(1, "c_{1}", "p->p->p"), q), p);
    }

    private static Term and(Term p, Term q) {
        return new App(new App(new Const(5, "c_{5}", "p->p->p"), q), p);
    }

    private static Term cTrue() {
        return new Const(8, "c_{8}", "p");
    }

    @Test
    void identityHypothesis() throws Exception {
        Var p = new Var(112);
        Term hEq = makeTruthEq(p);
        TypedH hLeaf = new TypedH(hEq, "H1");

        Term result = DeductionTransformer.transform(hEq, hLeaf, axioms);
        assertFalse(result.usesHypothesis(hEq));
        assertFalse(result.containsAnyHypothesis());
        assertEquals(makeTruthEq(imp(p, p)).traducBD(), result.type().traducBD());
    }

    @Test
    void weakeningKAndEquality() throws Exception {
        Var p = new Var(112), q = new Var(113), r = new Var(114);
        Term hEq = makeTruthEq(p);

        Term resK = DeductionTransformer.transform(hEq, makeAxiom(makeTruthEq(q), "axQ"), axioms);
        assertFalse(resK.containsAnyHypothesis());
        assertEquals(makeTruthEq(imp(p, q)).traducBD(), resK.type().traducBD());

        Term resEq = DeductionTransformer.transform(hEq, makeAxiom(makeEq(q, r), "axQR"), axioms);
        assertFalse(resEq.containsAnyHypothesis());
        assertEquals(makeEq(imp(p, q), imp(p, r)).traducBD(), resEq.type().traducBD());
    }

    @Test
    void symmetryTransitivityAndEquanimityUsingH() throws Exception {
        Var p = new Var(112), q = new Var(113);
        Term hEq = makeTruthEq(p);
        TypedH hLeaf = new TypedH(hEq, "H1");

        Term pEqTrue = axioms.makeM3(hLeaf);
        Term trueEqP = new TypedApp(new TypedS(pEqTrue.type()), pEqTrue);
        Term resSym = DeductionTransformer.transform(hEq, trueEqP, axioms);
        assertEquals(makeEq(imp(p, cTrue()), imp(p, p)).traducBD(), resSym.type().traducBD());

        Term axPQ = makeAxiom(makeEq(p, q), "axPQ");
        Term resTrans = DeductionTransformer.transform(hEq, new TypedApp(trueEqP, axPQ), axioms);
        assertEquals(makeEq(imp(p, cTrue()), imp(p, q)).traducBD(), resTrans.type().traducBD());

        Term resEq = DeductionTransformer.transform(hEq, new TypedApp(axPQ, hLeaf), axioms);
        assertEquals(makeTruthEq(imp(p, q)).traducBD(), resEq.type().traducBD());
    }

    @Test
    void leibnizModusPonensAndNestedDeduction() throws Exception {
        Var p = new Var(112), q = new Var(113), z = new Var(122);
        Term hEq = makeTruthEq(p);
        TypedH hLeaf = new TypedH(hEq, "H1");

        Term leibApp = new TypedApp(new TypedL(new Bracket(z, and(q, z))), axioms.makeM3(hLeaf));
        Term resLeib = DeductionTransformer.transform(hEq, leibApp, axioms);
        assertEquals(makeEq(imp(p, and(q, p)), imp(p, and(q, cTrue()))).traducBD(), resLeib.type().traducBD());

        Term mpA = new TypedApp(makeAxiom(makeTruthEq(imp(p, q)), "axPImpQ"), hLeaf);
        Term resMpA = DeductionTransformer.transform(hEq, mpA, axioms);
        assertEquals(makeTruthEq(imp(p, q)).traducBD(), resMpA.type().traducBD());

        Term h2Eq = makeTruthEq(q);
        Term inner = DeductionTransformer.transform(h2Eq, hLeaf, axioms);
        assertTrue(inner.usesHypothesis(hEq));
        assertFalse(inner.usesHypothesis(h2Eq));
        Term outer = DeductionTransformer.transform(hEq, inner, axioms);
        assertFalse(outer.containsAnyHypothesis());
        assertEquals(makeTruthEq(imp(p, imp(q, p))).traducBD(), outer.type().traducBD());
    }

    @Test
    void soundnessGuardsAndRoundTrips() throws Exception {
        Var p = new Var(112), q = new Var(113);
        Term hEq = makeTruthEq(p);
        TypedH hLeaf = new TypedH(hEq, "H1");

        ArrayList<Var> vars = new ArrayList<Var>();
        vars.add(p);
        ArrayList<Term> terms = new ArrayList<Term>();
        terms.add(q);
        assertThrows(TypeVerificationException.class, () -> new TypedApp(new TypedI(new Sust(vars, terms)), hLeaf));

        Term reparsedH = parseComb(hLeaf.toString());
        assertTrue(reparsedH instanceof TypedH);
        assertEquals(hEq, reparsedH.type());

        TypedD td = new TypedD(hEq, hLeaf, null, ctx.getSymbols());
        Term reparsedD = parseComb(td.toString());
        assertTrue(reparsedD instanceof TypedD);
        assertEquals(makeTruthEq(imp(p, p)).traducBD(), reparsedD.type().traducBD());

        Term hEqv = makeTruthEq(eqv(p, q));
        TypedM m4 = new TypedM(4, 0, new TypedH(hEqv, "H1"), "", "testuser");
        Term resM4 = DeductionTransformer.transform(hEqv, m4, axioms);
        assertEquals(makeEq(imp(eqv(p, q), p), imp(eqv(p, q), q)).traducBD(), resM4.type().traducBD());
    }

    @Test
    void quantifierVariableCaptureRejectedAndAvoidCaptureRenames() throws Exception {
        Var a = new Var(97), b = new Var(98), c = new Var(99), z = new Var(122);
        Const predP = new Const(20, "c_{20}", "p->p");
        Const predQ = new Const(21, "c_{21}", "p->p");
        Const predR = new Const(22, "c_{22}", "p->p->p");
        Const forallOp = new Const(61, "c_{61}", "(p->p)->p");

        Term pOfA = new App(predP, a);
        Term qOfA = new App(predQ, a);
        Term rOfAB = new App(new App(predR, b), a);
        Term rOfCB = new App(new App(predR, b), c);

        Term hEq = makeTruthEq(pOfA);
        Term pEqTrue = axioms.makeM3(new TypedH(hEq, "H1"));
        Term trueEqP = new TypedApp(new TypedS(pEqTrue.type()), pEqTrue);

        // Raw capturing Leibniz must be rejected by D_R
        Term badStep = new TypedApp(new TypedL(new Bracket(z, new App(forallOp, new Bracket(a, and(z, qOfA))))), trueEqP);
        assertThrows(TypeVerificationException.class, () -> DeductionTransformer.transform(hEq, badStep, axioms));

        // avoidCaptureForHypothesis alpha-renames a -> c and succeeds through D_R
        Term prevStep = makeAxiom(
            makeEq(new App(forallOp, new Bracket(a, rOfAB)), new App(forallOp, new Bracket(a, and(cTrue(), rOfAB)))),
            "prevStep"
        );
        Bracket safeLeib = DeductionTransformer.avoidCaptureForHypothesis(
            new Bracket(z, new App(forallOp, new Bracket(a, and(z, rOfAB)))), trueEqP
        );
        assertEquals(99, ((Bracket) ((App) safeLeib.t).q).x.indice);
        Term chained = new TypedApp(prevStep, new TypedApp(new TypedL(safeLeib), trueEqP));
        Term result = DeductionTransformer.transform(hEq, chained, axioms);
        assertEquals(
            makeEq(imp(pOfA, new App(forallOp, new Bracket(a, rOfAB))),
                   imp(pOfA, new App(forallOp, new Bracket(c, and(pOfA, rOfCB))))).traducBD(),
            result.type().traducBD()
        );
    }

    @Test
    void avoidCaptureSynchronizesRangeAndBodyInC62Quantifier() throws Exception {
        Var a = new Var(97), b = new Var(98), z = new Var(122);
        Const predP = new Const(20, "c_{20}", "p->p");
        Const predR = new Const(22, "c_{22}", "p->p->p");
        Const quantCtor = new Const(62, "c_{62}", "(p->p->p)->(p->p)->(p->p)->p");
        Const andOp = new Const(5, "c_{5}", "p->p->p");

        Term hEq = makeTruthEq(new App(predP, a));
        Term pEqTrue = axioms.makeM3(new TypedH(hEq, "H1"));
        Term trueEqP = new TypedApp(new TypedS(pEqTrue.type()), pEqTrue);

        Term quantExpr = new App(
            new App(new App(quantCtor, andOp), new Bracket(a, cTrue())),
            new Bracket(a, and(z, new App(new App(predR, b), a)))
        );
        Bracket safeLeib = DeductionTransformer.avoidCaptureForHypothesis(new Bracket(z, quantExpr), trueEqP);
        App outer = (App) safeLeib.t;
        assertEquals(99, ((Bracket) outer.q).x.indice);
        assertEquals(99, ((Bracket) ((App) outer.p).q).x.indice);
    }
}
