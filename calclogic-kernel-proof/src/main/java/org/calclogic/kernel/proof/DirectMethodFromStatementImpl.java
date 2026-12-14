package org.calclogic.kernel.proof;

import org.calclogic.kernel.spi.TheoremRef;
import org.calclogic.kernel.lambdacalculo.App;
import org.calclogic.kernel.lambdacalculo.Const;
import org.calclogic.kernel.lambdacalculo.Equation;
import org.calclogic.kernel.lambdacalculo.Sust;
import org.calclogic.kernel.lambdacalculo.Term;
import org.calclogic.kernel.lambdacalculo.TypeVerificationException;
import org.calclogic.kernel.lambdacalculo.TypedA;
import org.calclogic.kernel.lambdacalculo.TypedApp;
import org.calclogic.kernel.lambdacalculo.TypedI;
import org.calclogic.kernel.lambdacalculo.TypedM;
import org.calclogic.kernel.lambdacalculo.TypedS;
import org.calclogic.kernel.spi.TheoremRegistry;
import org.calclogic.kernel.spi.SymbolRegistry;

import java.util.List;

/**
 *
 * @author ronald
 */
public class DirectMethodFromStatementImpl extends StartingFromLeftMethodImpl implements DirectMethodFromStatement{

    public DirectMethodFromStatementImpl(){
        setInitVariables("DS");
    }

    /**
     * Indicates the header that a proof that starts with direct method must have.
     *  
     * @param nTeo: Number of the theorem to be proved, expressed in a string
     * @return The header message to be added to the proof
     */
    @Override
    public String header(String nTeo, Term beginFormula, String usr){
        return "By direct method<br>";
    }

    /**
     * TO BE OVERWRITTEN
     * 
     * The statement that is needed to prove may change inside a sub proof,
     * so this function calculates which that new statement is.
     *  
     * @param beginFormula: general statement to be proved, is the base to calculate 
     *                      al de sub statement in the sub proofs.
     * @return Term that represents the statement to be proved in the current sub proof,
     *         according to the demonstrarion method used
     */
    @Override
    public Term initFormula(Term beginFormula, Term proof, String usr){
        return beginFormula;
    }
    
    /**
     * Auxiliar method for "finishedBaseMethodProof" that implements the corresponding
     * logic according to the direct method.It assumes we have a proof that so far has proved A == ...== F
     * 
     * 
     * @param formulaBeingProved: Formula that the user is trying to prove in this proof/sub-proof
     * @param proof: The proof tree so far
     * @param username: name of the user doing the proof
     * @param TheoremRegistry
     * @param s
     * @param expr: The root of the proof tree, which is the last line
     * @param initialExpr: The expression (could be a theorem) from which the user started the demonstration
     * @param finalExpr: The last line in the demonstration that the user has made
     * @return new proof if finished, else returns the same proof
     * @throws org.calclogic.kernel.lambdacalculo.TypeVerificationException
     */
    @Override
    public Term auxFinBaseMethodProof(Term formulaBeingProved, Term proof, String username,
                TheoremRegistry TheoremRegistry, SymbolRegistry s, 
                Term expr, Term initialExpr, Term finalExpr) throws TypeVerificationException
    {
        // Case when we started from the theorem being proved
        Term rawFormula = formulaBeingProved;
        Term rhsGoal = ((App)((App)rawFormula).p).q.body();
        boolean isEqualityGoal = !rhsGoal.containT();
        formulaBeingProved = ((App)formulaBeingProved).q.body();
        finalExpr = finalExpr.body();
        initialExpr = initialExpr.body();

        // Direct Method on a propositional equivalence goal [P =_0 Q]:
        // if the user started from (P ≡ Q) and reached a proved theorem, wrap [(P ≡ Q) = T] with M_4 to close [P =_0 Q].
        Term equivStart = isEqualityGoal
                ? new App(new App(new Const(1, "c_{1}", false, 1, 1), rhsGoal), formulaBeingProved)
                : null;
        boolean startedFromEquiv = isEqualityGoal && equivStart.traducBD().equals(initialExpr.traducBD());

        if(formulaBeingProved.traducBD().equals(initialExpr.traducBD()) || startedFromEquiv) {
            // List of theorems solved by the user. We examine them to check if the current proof already reached one 
            List<TheoremRef> resuelves = TheoremRegistry.findAllProved(null);
            Term theorem; //, mt;
            Term equanimityExpr = null; // Expression with which equanimity will be applied
            int[] c = new int[1];
                    
            for(TheoremRef resu: resuelves){
                c[0] = 0;
                theorem = org.calclogic.kernel.parse.CombUtilities.getTerm(resu.getCombinatorStatement(), username, s); // This is the theorem that is in the database
                if (theorem == null) continue;
                Term noEqTheo = ((Term)theorem).setToPrinting(resu.getVariables(),s,c);
                //System.out.println(c);
                //mt = new App(new App(new Const("c_{1}"),new Const("true")),noEqTheo); // theorem == true
                // acomodar esto para crear mt dependiendo de los metateoremas que se tienen guardados

                // We don't want to unify with the formulaBeingProved itself if it was already demonstrated
                if (noEqTheo.equals(formulaBeingProved)){
                    ;
                }
                // If the current theorem or theorem==true matches the final expression
                else if(noEqTheo.equals(finalExpr)){ //|| mt.equals(finalExpr)){
                    equanimityExpr = new TypedM(c[0],resu.getNumber(),username);
                }
                else {
                    // Check if the last line of the proof (finalExpr) is an instance of an already demonstrated theorem
                    // >>> It would not work if we did it backwards: (finalExpr, theorem)
                    Equation eq = new Equation(noEqTheo, finalExpr);
                    Sust sust = eq.mgu(/*s,*/false);

                    // Case whe lanst line is an instantiation of the compared theorem
                    if (sust != null) {
                        // The equanimity is applied with the instantiated theorem
                        equanimityExpr = new TypedApp(new TypedI(sust), new TypedM(c[0],resu.getNumber(), username)); 
                    }
                }
                if (equanimityExpr != null){
                    Term closed = new TypedApp(new TypedApp(new TypedS(proof.type()), proof), equanimityExpr);
                    if (startedFromEquiv) {
                        return new TypedM(4, 1, closed, rawFormula.traducBD().toString(), username);
                    }
                    return closed;
                }
            }
        }
        return proof; 
    }
    
    /**
     * This function delete the last part of the proof depends of the method
     * 
     * @param proof: The current proof
     * @return proof without the last part of the proof that finish the proof
     */
    public Term deleteFinishProof(Term proof) {
        return ((App)((App)proof).p).q;
    }
}