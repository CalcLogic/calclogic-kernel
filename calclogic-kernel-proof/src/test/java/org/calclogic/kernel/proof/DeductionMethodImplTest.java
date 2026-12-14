package org.calclogic.kernel.proof;

import java.util.List;
import org.calclogic.kernel.lambdacalculo.App;
import org.calclogic.kernel.lambdacalculo.Const;
import org.calclogic.kernel.lambdacalculo.Term;
import org.calclogic.kernel.lambdacalculo.TypedD;
import org.calclogic.kernel.lambdacalculo.TypedH;
import org.calclogic.kernel.lambdacalculo.Var;
import org.calclogic.kernel.parse.ProofMethodUtilities;
import org.calclogic.kernel.spi.InMemoryTheoryContext;
import org.calclogic.kernel.spi.KernelContextHolder;
import org.junit.jupiter.api.AfterEach;
import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.*;

/**
 * JUnit 5 tests for DeductionMethodImpl and CrudOperationsImpl in calclogic-kernel-proof
 * (zero Spring/Hibernate/DB dependencies).
 */
class DeductionMethodImplTest {

    private InMemoryTheoryContext ctx;
    private DeductionMethodImpl deMethod;
    private CrudOperationsImpl crudOps;

    @BeforeEach
    void setUp() {
        ctx = new InMemoryTheoryContext();
        KernelContextHolder.set(ctx);
        deMethod = new DeductionMethodImpl();
        deMethod.setSymbolRegistry(ctx.getSymbols());
        deMethod.setTheoremRegistry(ctx.getTheorems());
        crudOps = new CrudOperationsImpl(ctx.getSymbols(), ctx.getTheorems());
    }

    @AfterEach
    void tearDown() {
        KernelContextHolder.clear();
    }

    private static Term makeTruthEq(Term body) {
        return new App(new App(new Const(0, "=", "x0->x0->p"), new Const(-1, "T", "p")), body).abstractEq(null);
    }

    private static Term imp(Term p, Term q) {
        return new App(new App(new Const(2, "c_{2}", "p->p->p"), q), p);
    }

    private static Term conseq(Term q, Term p) {
        return new App(new App(new Const(3, "c_{3}", "p->p->p"), p), q);
    }

    @Test
    void initFormulaAndExtractHypothesisForImplicationAndConsequence() {
        Var p = new Var(112), q = new Var(113);

        Term impGoal = makeTruthEq(imp(p, q));
        assertEquals(makeTruthEq(q).traducBD(), deMethod.initFormula(impGoal, null, "u").traducBD());
        assertEquals(makeTruthEq(p).traducBD(), DeductionMethodImpl.extractAntecedent(impGoal).traducBD());

        Term conseqGoal = makeTruthEq(conseq(q, p));
        assertEquals(makeTruthEq(q).traducBD(), deMethod.initFormula(conseqGoal, null, "u").traducBD());
        assertEquals(makeTruthEq(p).traducBD(), DeductionMethodImpl.extractAntecedent(conseqGoal).traducBD());
    }

    @Test
    void finishedLinearRecursiveMethodClosesImplicationProof() {
        Var p = new Var(112);
        Term impGoal = makeTruthEq(imp(p, p));
        TypedH hLeaf = new TypedH(makeTruthEq(p), "H1");

        Term closed = deMethod.finishedLinearRecursiveMethodProof("u", impGoal, hLeaf);
        assertTrue(closed instanceof TypedD);
        assertFalse(closed.containsAnyHypothesis());
        assertEquals(impGoal.traducBD(), closed.type().traducBD());
    }

    @Test
    void crudOperationsCollectsNestedActiveHypotheses() {
        Var p = new Var(112), q = new Var(113), r = new Var(114);
        Term nestedGoal = makeTruthEq(imp(p, imp(q, r)));
        Term methodTerm = ProofMethodUtilities.getTerm("DE (DE DS)");

        List<Term> hyps = crudOps.getActiveHypotheses(nestedGoal, methodTerm, null, "u");
        assertEquals(2, hyps.size());
        assertEquals(makeTruthEq(p).traducBD(), hyps.get(0).traducBD());
        assertEquals(makeTruthEq(q).traducBD(), hyps.get(1).traducBD());
    }
}
