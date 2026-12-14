package org.calclogic.kernel.proof;

import org.calclogic.kernel.lambdacalculo.App;
import org.calclogic.kernel.lambdacalculo.Bracket;
import org.calclogic.kernel.lambdacalculo.Const;
import org.calclogic.kernel.lambdacalculo.Sust;
import org.calclogic.kernel.lambdacalculo.Term;
import org.calclogic.kernel.lambdacalculo.TypeVerificationException;
import org.calclogic.kernel.lambdacalculo.TypedA;
import org.calclogic.kernel.lambdacalculo.TypedApp;
import org.calclogic.kernel.lambdacalculo.TypedD;
import org.calclogic.kernel.lambdacalculo.TypedI;
import org.calclogic.kernel.lambdacalculo.TypedS;
import org.calclogic.kernel.lambdacalculo.Var;
import org.calclogic.kernel.parse.CombUtilities;
import java.util.ArrayList;
import java.util.List;
import java.util.logging.Level;
import java.util.logging.Logger;

/**
 * Deduction Metatheorem (Assume the Antecedent, DE) linear recursive proof method.
 * Supports both implication [H => Q] (c_{2}) and consequence [Q <= H] (c_{3}).
 */
public class DeductionMethodImpl extends GenericProofMethodImpl implements DeductionMethod {

    private static final String AX_CONS_DEF = "= (\\Phi_{bb} \\Phi_{b} c_{2}) (\\Phi_{cb} c_{3} \\Phi_{cb})"; // [p <= q = q => p]

    public DeductionMethodImpl() {
        setInitVariables("DE");
    }

    public static int mainOperatorId(Term beginFormula) {
        Term body = ((App) beginFormula).q.body();
        return ((Const) ((App) ((App) body).p).p).getId();
    }

    /**
     * Extracts the antecedent H as a closed abstracted equality [H = T].
     * For c_{2} (H => Q): curried as (c_{2} Q H), so H is body.q.
     * For c_{3} (Q <= H): curried as (c_{3} H Q), so H is body.p.q.
     */
    public static Term extractAntecedent(Term beginFormula) {
        Term body = ((App) beginFormula).q.body();
        int opId = ((Const) ((App) ((App) body).p).p).getId();
        Term hBody = (opId == 3) ? ((App) ((App) body).p).q : ((App) body).q;
        return new App(new App(new Const(0, "=", "x0->x0->p"), new Const(-1, "T", "p")), hBody).abstractEq(null);
    }

    /**
     * Extracts the consequent Q as a closed abstracted equality [Q = T].
     * For c_{2} (H => Q): curried as (c_{2} Q H), so Q is body.p.q.
     * For c_{3} (Q <= H): curried as (c_{3} H Q), so Q is body.q.
     */
    public static Term extractConsequent(Term beginFormula) {
        Term body = ((App) beginFormula).q.body();
        int opId = ((Const) ((App) ((App) body).p).p).getId();
        Term qBody = (opId == 3) ? ((App) body).q : ((App) ((App) body).p).q;
        return new App(new App(new Const(0, "=", "x0->x0->p"), new Const(-1, "T", "p")), qBody).abstractEq(null);
    }

    @Override
    public Term initFormula(Term beginFormula, Term proof, String usr) {
        return extractConsequent(beginFormula);
    }

    @Override
    public String header(String statement, Term beginFormula, String usr) {
        Term hypEq = extractAntecedent(beginFormula);
        String hypLatex = hypEq.toStringLaTeX(SymbolRegistry, "", null);
        return "Assuming $" + hypLatex + "$, the following must be proved:<br>" + statement + "Sub Proof:<br>";
    }

    /**
     * Returns true when `formulaBeingProved` has the form `[P = c_{8}]` (i.e. `P ≡ true`).
     */
    public static boolean isEquivTrueGoal(Term formulaBeingProved) {
        if (!(formulaBeingProved instanceof App) || !(((App) formulaBeingProved).p instanceof App)) {
            return false;
        }
        Term rhs = ((App) ((App) formulaBeingProved).p).q.body();
        return rhs instanceof Const && ((Const) rhs).getId() == 8;
    }

    @Override
    public Term finishedLinearRecursiveMethodProof(String user, Term formulaBeingProved, Term proof) {
        try {
            Term hypEq = extractAntecedent(formulaBeingProved);
            Term dProof = new TypedD(hypEq, proof, user, TypedA.symbols());

            int opId = mainOperatorId(formulaBeingProved);
            Term result = dProof;
            if (opId == 3) {
                // Convert [H => Q = T] to [Q <= H = T] via [p <= q = q => p]
                Term body = ((App) formulaBeingProved).q.body();
                Term qBody = ((App) body).q;
                Term hBody = ((App) ((App) body).p).q;

                Term ax = CombUtilities.getTerm("A^{" + AX_CONS_DEF + "}", user, TypedA.symbols());
                ArrayList<Var> vars = new ArrayList<Var>();
                Term cur = ((App) ax.type()).q;
                while (cur instanceof Bracket) {
                    vars.add(((Bracket) cur).x);
                    cur = ((Bracket) cur).t;
                }
                ArrayList<Term> terms = new ArrayList<Term>();
                terms.add(qBody);
                terms.add(hBody);
                Term inst = new TypedApp(new TypedI(new Sust(vars, terms)), ax); // [Q <= H = H => Q]
                Term sym = new TypedApp(new TypedS(), inst);                      // [H => Q = Q <= H]
                result = new TypedApp(sym, dProof);                               // [Q <= H = T]
            }
            if (isEquivTrueGoal(formulaBeingProved)) {
                // Wrap [P = T] with (S A^{= T c_{8}}) to yield [P = c_{8}] (i.e. P ≡ true)
                Term tEqTrue = CombUtilities.getTerm("(S A^{= T c_{8}})", user, TypedA.symbols());
                result = new TypedApp(result, tEqTrue);
            }
            return result;
        } catch (TypeVerificationException e) {
            Logger.getLogger(DeductionMethodImpl.class.getName()).log(Level.SEVERE, null, e);
        }
        return proof;
    }

    @Override
    public String closingComment(Term proof, Term beginFormula, String usr) {
        return "$\\therefore~" + proof.type().toStringLaTeX(SymbolRegistry, "", null) + "$";
    }

    @Override
    public Term deleteFinishProof(Term proof) {
        if (proof instanceof TypedD) {
            return ((TypedD) proof).getSubProof();
        }
        if (proof instanceof TypedApp) {
            TypedApp app = (TypedApp) proof;
            if (app.q instanceof TypedD) {
                return ((TypedD) app.q).getSubProof();
            }
            if (app.p instanceof TypedD) {
                return ((TypedD) app.p).getSubProof();
            }
            if (app.p instanceof TypedApp && ((TypedApp) app.p).q instanceof TypedD) {
                return ((TypedD) ((TypedApp) app.p).q).getSubProof();
            }
        }
        return proof;
    }
}
