package org.calclogic.kernel.proof;

import org.calclogic.kernel.lambdacalculo.App;
import org.calclogic.kernel.lambdacalculo.Sust;
import org.calclogic.kernel.lambdacalculo.Term;
import org.calclogic.kernel.lambdacalculo.TypeVerificationException;
import org.calclogic.kernel.lambdacalculo.TypedA;
import org.calclogic.kernel.lambdacalculo.TypedApp;
import org.calclogic.kernel.lambdacalculo.TypedI;
import org.calclogic.kernel.lambdacalculo.TypedM;
import org.calclogic.kernel.lambdacalculo.TypedS;
import org.calclogic.kernel.lambdacalculo.Var;
import org.calclogic.kernel.parse.CombUtilities;

import java.util.List;

/**
 *
 * @author ronald
 */
public class AndIntroductionMethodImpl extends GenericProofMethodImpl implements AndIntroductionMethod {

    public AndIntroductionMethodImpl(){
        setInitVariables("AI");
    }

    /**
     * Indicates the header that a proof that starts with and introduction
     * method must have.
     *  
     * @param statement: New statement that needs to be proved according to this method
     * @return The header message to be added to the proof
     */
    @Override
    public String header(String statement, Term beginFormula, String usr){
        return "By proof by parts method the following subproofs must be proved:<br><br>";
    }

    /**
     * Auxiliar method for "finishedBranchedRecursiveMethodProof" that implements the corresponding
     * logic according to the and introduction method.
     *
     * It will return a new proof tree that connects in one proof of P/\Q,
     * two independent sub proofs of P and Q
     *
     * @param user
     * @param originalTerm: The current proof  
     * @param vars: List of variables for doing parallel substitution
     * @param terms: List of terms for doing parallel substitution
     * @param finalProof: The proof of second sub proof
     * @return axiom tree that will later be used to build the complete proof
     * @throws org.calclogic.kernel.lambdacalculo.TypeVerificationException
     */
    @Override
    protected Term auxFinBranchedRecursiveMethodProof(String user, Term originalTerm, List<Var> vars, List<Term> terms, Term finalProof)
            throws TypeVerificationException
    {
        // This string says: (true == q) == q
        //String str = "= \\Phi_{} (\\Phi_{cb} c_{8} c_{1})";
        
        //Term st = CombUtilities.getTerm(str,null);

        // We make the formula above to be treated as an axiom
        //TypedA A = new TypedA(st, user);
        Term fProofType = finalProof.type();
        int[] c = new int[1];
        c[0] = 0;
        fProofType.setToPrinting(null,SymbolRegistry,c);
        
        //finalProof pudo no haber terminado, por lo que puede ser una igualdad distinta de [q=T]
        if (!fProofType.containT())
           finalProof = new TypedM(5,c[0],finalProof,"= T c_{8}",user);
        else
           finalProof = new TypedM(3,c[0],finalProof,"= T c_{8}",user);

        // Substitution [q := lastLine]
        /*vars.add(0, new Var(113)); // Letter 'q'
        terms.add(0,finalProof.type().setToPrint(SymbolRegistry));
        Sust sus = new Sust(vars, terms);*/

        // We give the instantiation format to the substitution above
        //TypedI I = new TypedI(sus);

        //Term auxiliarTree = new TypedApp(new TypedApp(new TypedS(),new TypedApp(I,A)),finalProof);
        Term auxiliarTree = new TypedApp(new TypedS(),finalProof);

        Term firstProof = ((App)originalTerm).q;
        Term firstStAndTrue = ((App)((App)originalTerm).p).p;
        Term leibniz = ((App)((App)((App)originalTerm).p).q).p;

        return new TypedApp(new TypedApp(firstStAndTrue,new TypedApp(leibniz,auxiliarTree)),firstProof);
    }
    
    /**
     * This function returns the closing comment of the proof i.e. the conclusion of the proof
     * 
     * @param proof: The current proof
     * @return String with the closing comment of the proof
     */
    @Override
    public String closingComment(Term proof, Term beginFormula, String usr) {
        return "Using And Introduction: $\\therefore~"+proof.type().toStringLaTeX(SymbolRegistry, "",null)+"$";
    }
}