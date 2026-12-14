/*
 * To change this license header, choose License Headers in Project Properties.
 * To change this template file, choose Tools | Templates
 * and open the template in the editor.
 */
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
 * @author feder
 */
public class DirectMethodFromTheoremImpl extends DirectMethodFromStatementImpl implements DirectMethodFromTheorem {
    
    public DirectMethodFromTheoremImpl(){
        setInitVariables("DT");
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
        formulaBeingProved = ((App)formulaBeingProved).q.body();
        finalExpr = finalExpr.body();
        initialExpr = initialExpr.body();

        // Case when we started from another theorem
        if(finalExpr.equals(formulaBeingProved)) { 
            Term aux = new App(new App(new Const(0,"="),new Const(-1,"T")),initialExpr).abstractEq(null);
            TypedA A = new TypedA(aux.traducBD(),username);

            if (A.getNSt().equals("")) { 
                if (!(initialExpr instanceof App) || !(((App)initialExpr).p instanceof App)
                        || !(((App)((App)initialExpr).p).p instanceof Const)) {
                    return proof;
                }
                try {
                    int idOp = ((Const)((App)((App)initialExpr).p).p).getId();
                    initialExpr= new App(new App(new Const(0,"="),((App)((App)initialExpr).p).q),((App)initialExpr).q);
                    initialExpr = initialExpr.abstractEq(null).traducBD(); 
                    Term M = new TypedM(idOp,initialExpr,username); 
                    return new TypedApp(proof, M);
                } catch (Exception e) {
                    return proof;
                }
            }
            else 
                return new TypedApp(proof, A);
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
        return ((App)proof).p;
    }
}
