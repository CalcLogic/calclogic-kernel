package org.calclogic.kernel.proof;

import org.calclogic.kernel.lambdacalculo.App;
import org.calclogic.kernel.lambdacalculo.Const;
import org.calclogic.kernel.lambdacalculo.Term;
import org.calclogic.kernel.lambdacalculo.TypeVerificationException;
import org.calclogic.kernel.lambdacalculo.TypedA;
import org.calclogic.kernel.lambdacalculo.TypedApp;
import org.calclogic.kernel.lambdacalculo.TypedS;
import org.calclogic.kernel.lambdacalculo.TypedTerm;
import org.calclogic.kernel.parse.CombUtilities;
import org.calclogic.kernel.spi.TheoremRegistry;
import org.calclogic.kernel.spi.SymbolRegistry;

/**
 *
 * @author ronald
 */
public class WeakeningStrengtheningRightMethodImpl extends WeakeningStrengtheningLeftMethodImpl implements WeakeningStrengtheningRightMethod{

    public WeakeningStrengtheningRightMethodImpl(){
        Bool = false;
        setInitVariables("WR");
    }

    /**
     * Indicates the header that a proof that starts with strengthening method must have.
     *  
     * @param nTeo: Number of the theorem to be proved, expressed in a string
     * @return The header message to be added to the proof
     */
    @Override
    public String header(String nTeo, Term beginFormula, String usr){
        String word = "";
        if (beginFormula instanceof App && ((App)beginFormula).q.body() instanceof App && 
            ((App)((App)beginFormula).q.body()).p instanceof App && 
            ((App)((App)((App)beginFormula).q.body()).p).p instanceof Const &&
            ((Const)((App)((App)((App)beginFormula).q.body()).p).p).getId() == 2)
            word = "strengthening";
        else
            word = "weakening";
        return "By "+word+" method<br>";
    }
    
    /**
     * Auxiliar method for "finishedBaseMethodProof" that implements the corresponding
     * logic according to the transitivity method.It assumes we have a proof that so far has proved A == ...== F
     * 
     * 
     * @param formulaBeingProved: Formula that the user is trying to prove in this proof/sub-proof
     * @param proof: The proof tree so far
     * @param username: name of the user doing the proof
     * @param TheoremRegistry
     * @param SymbolRegistry
     * @param expr: The root of the proof tree, which is the last line
     * @param initialExpr: The expression (could be a theorem) from which the user started the demonstration
     * @param finalExpr: The last line in the demonstration that the user has made
     * @return new proof if finished, else returns the same proof
     * @throws org.calclogic.kernel.lambdacalculo.TypeVerificationException
     */
    @Override
    public Term auxFinBaseMethodProof(Term formulaBeingProved, Term proof, String username,
                TheoremRegistry TheoremRegistry, SymbolRegistry SymbolRegistry, 
                Term expr, Term initialExpr, Term finalExpr) throws TypeVerificationException
    {
        return auxFinBaseMethodReversed(formulaBeingProved, proof, username, TheoremRegistry, 
                                        SymbolRegistry, expr, initialExpr, finalExpr);
    }
    
    /**
     * This function delete the last part of the proof depends of the method
     * 
     * @param proof: The current proof
     * @return proof without the last part of the proof that finish the proof
     */
    public Term deleteFinishProof(Term proof) {
        return ((App)proof).q;
    }
}