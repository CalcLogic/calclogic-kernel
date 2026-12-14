package org.calclogic.kernel.lambdacalculo;

import org.calclogic.kernel.parse.CombUtilities;
import org.calclogic.kernel.spi.KernelContextHolder;
import org.calclogic.kernel.spi.SymbolRegistry;
import org.calclogic.kernel.spi.TheoremRef;
import org.calclogic.kernel.spi.TheoremRegistry;

/**
 * Typed axiom/theorem leaf in a CalcLogic derivation tree.
 * Resolves symbol and theorem metadata via thread-local [KernelContextHolder] (no global static state).
 */
public class TypedA extends Const implements TypedTerm {

    protected String variables_;
    protected final String nSt_;
    protected final String combDBType_;

    public static SymbolRegistry symbols() {
        return KernelContextHolder.get().getSymbols();
    }

    public static TheoremRegistry theorems() {
        return KernelContextHolder.get().getTheorems();
    }

    public TypedA(Term type, String variables, String nSt, String combDBType) {
        super("A");
        type_ = type;
        variables_ = variables;
        nSt_ = nSt;
        combDBType_ = combDBType;
    }

    public TypedA(Term type) {
        super("A");
        variables_ = type.stFreeVars();
        type_ = type.abstractEq(null);
        combDBType_ = type_.traducBD().toString();
        nSt_ = "";
    }

    public TypedA(Term type, String user) {
        super("A");
        type_ = type;
        combDBType_ = type.toString();
        TheoremRef r = theorems().findByCombinator(combDBType_, null);
        if (r != null) {
            variables_ = r.getVariables();
            nSt_ = r.getNumber();
        } else {
            variables_ = "";
            nSt_ = "";
        }
    }

    public TypedA(String nTeo, String user) {
        super("A");
        TheoremRef r = theorems().findByNumber(nTeo, null);
        if (r != null) {
            type_ = CombUtilities.getTerm(r.getCombinatorStatement(), user, symbols());
            combDBType_ = r.getCombinatorStatement();
            variables_ = r.getVariables();
            nSt_ = r.getNumber();
        } else {
            type_ = null;
            combDBType_ = "";
            variables_ = "";
            nSt_ = "";
        }
    }

    public TypedA(Term type, String comb, String user) {
        super("A");
        TheoremRef r = theorems().findByCombinator(comb, null);
        type_ = type;
        combDBType_ = comb;
        if (r != null) {
            variables_ = r.getVariables();
            nSt_ = r.getNumber();
        } else {
            variables_ = "";
            nSt_ = "";
        }
    }

    @Override
    public Term type() {
        if (variables_ != null && !variables_.equals("")) {
            return type_.evaluar(variables_);
        } else {
            return type_.evaluar();
        }
    }

    public String getCombDBType() {
        return combDBType_;
    }

    public String getNSt() {
        return nSt_;
    }

    public String getVariables() {
        return variables_;
    }
}
