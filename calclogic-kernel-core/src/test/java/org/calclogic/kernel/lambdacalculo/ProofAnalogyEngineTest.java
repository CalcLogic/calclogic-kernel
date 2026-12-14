package org.calclogic.kernel.lambdacalculo;

import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import org.calclogic.kernel.parse.CombUtilities;
import org.calclogic.kernel.spi.InMemoryTheoryContext;
import org.calclogic.kernel.spi.KernelContextHolder;
import org.calclogic.kernel.spi.SymbolDef;
import org.junit.jupiter.api.AfterEach;
import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.*;

/**
 * JUnit 5 tests for ProofAnalogyEngine in the decoupled calclogic-kernel-core module.
 */
class ProofAnalogyEngineTest {

    private InMemoryTheoryContext ctx;

    @BeforeEach
    void setUp() {
        ctx = new InMemoryTheoryContext();
        int[] termConsts = {25, 42, 43, 72, 73};
        for (int id : termConsts) {
            ctx.registerSymbol(new SymbolDef(id, "t", "c" + id, 0));
        }
        int[] binOps = {24, 55, 57, 70, 71, 74};
        for (int id : binOps) {
            ctx.registerSymbol(new SymbolDef(id, "t->t->t", "op" + id, 2));
        }
        ctx.registerSymbol(new SymbolDef(75, "t->t->p", "rel", 2));
        KernelContextHolder.set(ctx);
    }

    @AfterEach
    void tearDown() {
        KernelContextHolder.clear();
    }

    private Const sym(int id) {
        SymbolDef def = ctx.getSymbols().getSymbol(id);
        return new Const(id, "c_{" + id + "}", def != null ? def.getType() : "p->p->p");
    }

    private Term bin(int opId, Term left, Term right) {
        return new App(new App(sym(opId), right), left);
    }

    private static Term makeEq(Term lhs, Term rhs) {
        return new App(new App(new Const(0, "=", "x0->x0->p"), rhs), lhs).abstractEq(null);
    }

    private TypedA makeAxiom(Term eq, String name) {
        String combStr = eq.traducBD().toString();
        Term parsedComb = CombUtilities.getTerm(combStr, null, ctx.getSymbols());
        assertNotNull(parsedComb);
        String freeVars = eq.freeVarsFromAbstractedEq();
        String boundVars = eq.getBoundVarsComma();
        String vars = (boundVars != null ? boundVars : "") + ";" + (freeVars != null ? freeVars : "");
        if (";".equals(vars)) vars = "";
        return new TypedA(parsedComb, vars, name, combStr);
    }

    private class InMemoryLibrary implements ProofAnalogyEngine.TheoryLibraryProvider {
        private final Map<String, List<ProofAnalogyEngine.CandidateTheorem>> byPure =
            new HashMap<String, List<ProofAnalogyEngine.CandidateTheorem>>();

        void add(String name, TypedA axiom) {
            ProofAnalogyEngine.CandidateTheorem cand = ProofAnalogyEngine.createCandidate(name, axiom);
            byPure.computeIfAbsent(cand.pureCombinator, k -> new ArrayList<ProofAnalogyEngine.CandidateTheorem>()).add(cand);
        }

        @Override
        public List<ProofAnalogyEngine.CandidateTheorem> findByPureCombinator(String pureCombinator) {
            return byPure.getOrDefault(pureCombinator, new ArrayList<ProofAnalogyEngine.CandidateTheorem>());
        }

        @Override
        public Const getConst(int symbolId) {
            return sym(symbolId);
        }
    }

    @Test
    void booleanAlgebraDualityWithLeibnizAndTransitivity() throws Exception {
        Var x = new Var(120), y = new Var(121), z = new Var(122);
        TypedA idJoin   = makeAxiom(makeEq(bin(70, x, sym(72)), x), "BA.IdJoin");
        TypedA commJoin = makeAxiom(makeEq(bin(70, x, y), bin(70, y, x)), "BA.CommJoin");
        TypedA idMeet   = makeAxiom(makeEq(bin(71, x, sym(73)), x), "BA.IdMeet");
        TypedA commMeet = makeAxiom(makeEq(bin(71, x, y), bin(71, y, x)), "BA.CommMeet");

        InMemoryLibrary lib = new InMemoryLibrary();
        lib.add("BA.IdJoin", idJoin);
        lib.add("BA.CommJoin", commJoin);
        lib.add("BA.IdMeet", idMeet);
        lib.add("BA.CommMeet", commMeet);

        Term proof = new TypedApp(new TypedApp(new TypedL(new Bracket(z, bin(70, z, y))), idJoin), commJoin);
        List<ProofAnalogyEngine.AnalogyResult> results = ProofAnalogyEngine.findAnalogies(proof, lib);
        assertEquals(1, results.size());
        assertEquals(makeEq(bin(71, bin(71, x, sym(73)), y), bin(71, y, x)).traducBD(), results.get(0).targetStatement.traducBD());
    }

    @Test
    void crossTheoryTransferSetTheoryToArithmeticAlignsVariableNames() throws Exception {
        Var a = new Var(97), b = new Var(98), x = new Var(120), y = new Var(121);
        TypedA setId   = makeAxiom(makeEq(bin(24, a, sym(25)), a), "Set.IdUnion");
        TypedA setComm = makeAxiom(makeEq(bin(24, a, b), bin(24, b, a)), "Set.CommUnion");

        ArrayList<Var> vars = new ArrayList<Var>();
        vars.add(a);
        vars.add(b);
        ArrayList<Term> terms = new ArrayList<Term>();
        terms.add(sym(25));
        terms.add(a);
        Term setProof = new TypedApp(new TypedApp(new TypedI(new Sust(vars, terms)), setComm), setId);

        InMemoryLibrary arithLib = new InMemoryLibrary();
        arithLib.add("A.2", makeAxiom(makeEq(bin(55, x, sym(42)), x), "A.2"));
        arithLib.add("A.4", makeAxiom(makeEq(bin(55, x, y), bin(55, y, x)), "A.4"));
        arithLib.add("A.6", makeAxiom(makeEq(bin(57, x, sym(43)), x), "A.6"));
        arithLib.add("A.9", makeAxiom(makeEq(bin(57, x, y), bin(57, y, x)), "A.9"));

        List<ProofAnalogyEngine.AnalogyResult> results = ProofAnalogyEngine.findAnalogies(setProof, arithLib);
        assertEquals(2, results.size());

        Set<String> statements = new HashSet<String>();
        for (ProofAnalogyEngine.AnalogyResult r : results) {
            statements.add(r.targetStatement.traducBD().toString());
        }
        assertTrue(statements.contains(makeEq(bin(55, sym(42), x), x).traducBD().toString()));
        assertTrue(statements.contains(makeEq(bin(57, sym(43), x), x).traducBD().toString()));
    }

    @Test
    void rejectsMissingPremiseAndInconsistentOperatorMapping() throws Exception {
        Var x = new Var(120), y = new Var(121), z = new Var(122);
        TypedA idJoin   = makeAxiom(makeEq(bin(70, x, sym(72)), x), "BA.IdJoin");
        TypedA commJoin = makeAxiom(makeEq(bin(70, x, y), bin(70, y, x)), "BA.CommJoin");
        Term proof = new TypedApp(new TypedApp(new TypedL(new Bracket(z, bin(70, z, y))), idJoin), commJoin);

        InMemoryLibrary incomplete = new InMemoryLibrary();
        incomplete.add("BA.IdMeet", makeAxiom(makeEq(bin(71, x, sym(73)), x), "BA.IdMeet"));
        assertTrue(ProofAnalogyEngine.findAnalogies(proof, incomplete).isEmpty());

        InMemoryLibrary inconsistent = new InMemoryLibrary();
        inconsistent.add("Other.Id", makeAxiom(makeEq(bin(71, x, sym(73)), x), "Other.Id"));
        inconsistent.add("Other.Comm", makeAxiom(makeEq(bin(74, x, y), bin(74, y, x)), "Other.Comm"));
        assertTrue(ProofAnalogyEngine.findAnalogies(proof, inconsistent).isEmpty());
    }
}
