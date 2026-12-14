/*
 * To change this template, choose Tools | Templates
 * and open the template in the editor.
 */
package org.calclogic.kernel.lambdacalculo;

import org.calclogic.kernel.spi.SymbolDef;
import org.calclogic.kernel.spi.AbbreviationRegistry;
import org.calclogic.kernel.spi.SymbolRegistry;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.Iterator;
import java.util.List;

/**
 *
 * @author federico
 */
public class Bracket extends Term{
    public Var x;
    public Term t;
    public String tipo;

    public Bracket(Var x, Term t, String tipo) {
        this.x = x;
        this.t = t;
        this.tipo = tipo;
        type_ = null;
    }
    
    
    public Bracket(Var x1,Term t1)
    {
        x=x1;
        t=t1;
        type_ = null;
    }
    
    public int x()
    {
        return x.indice;
    }
    
    public boolean occur(Var y)
    {
         if(x.equals(y))
             return false;
         else
             return t.occur(y);
    }
    
    public String position(Var y)
    {
         if(x.equals(y))
             return "3";
         else {
            if (t.occur(y))
             return "1"+t.position(y);
            else
             return "3";
         }
    }
    
    @Override
    public Term subterm(String position) {
        if (position.equals(""))
           return this;
        else if (position.charAt(0) == '1')
           return subterm(position.substring(1));
        else
           return null;
    }
    
    public Term sust(Var x,Term t)
    {
        if (this.x.equals(x)) {
            return this;
        }
        return new Bracket(this.x,this.t.sust(x, t));
    }
    
    public Term sustWithoutClone(Var x,Term t) {
        if (this.x.equals(x)) {
            return this;
        }
        return new Bracket(this.x,this.t.sustWithoutClone(x, t));
    }
    
    public Term type()
    {
        return type_;
    }
    
    public int nPhi()
    {
        return 0;
    }
    
    public boolean containTypedA()
    {
        return t.containTypedA();
    }
    
    public boolean containT()
    {
        return t.containT();
    }
    
    public void getAxioms(List<String> l)
    {
        t.getAxioms(l);
    }
    
    public Term leibniz(int z, String subtermId, String thisId, SymbolRegistry s)
    {
       if (thisId.equals(subtermId))
           return new Var(z);
       else
           return new Bracket(x,t.leibniz(z, subtermId, thisId+"("+this.hashCode()+")", s));
    }
    
    public boolean isIdFunction() {
       return t.equals(x);
    }
    
    public int setAlias(int currentAlia)
    {
        if(t.alias != null)
        {
            t.alias = t.alias+"@"+currentAlia;
            currentAlia++;
        }
        
        currentAlia = t.setAlias(currentAlia);
        return currentAlia;
    }
    
    public Term bracketAbsSH(Var y)
    {
        return t.bracketAbsSH(x).bracketAbsSH(y);
    }
    
    public Term bracketAbsBD(Var y)
    {
        return t.bracketAbsBD(x).bracketAbsBD(y);
    }
    
    public Term bracketAbsBD()
    {
        return t.bracketAbsBD(x);
    }
    
    public Term traducBD()
    {
        return t.traducBD().bracketAbsBD(x);
    }
    
    public Term traducBD(List<String> l)
    {
        l.add(0,((char)x.indice)+"");
        return t.traducBD().bracketAbsBD(x);
    }
    
    public List<Term> contandotraducBD()
    {
        List<Term> list=t.contandotraducBD();
        for (int i=0; i<list.size(); i++) {
            Var xaux = new Var(x.indice);
            list.set(i,new Bracket(xaux, list.get(i)));            
        }
        list.add(t.traducBD().bracketAbsBD(x));
        
        return list;
    }
    
    public Term deleteLambdAtZScope(Var z) {
        if (t.occur(z))
            return t.deleteLambdAtZScope(z);
        else
            return this;
    }
    
    public int maxVar()
    {
        int max = t.maxVar();
        return (max == x.indice?max-1:max);
    }
    
    public int fresh(int n, int[] max)
    {
        max[0] = Math.max(x.indice, max[0]);
        if (max[0] == 114) {
            max[0] = 115;
        }
        int sub = t.fresh(n, max);
        return (x.indice == n ? n : sub);
    }
    
    public int absoluteFresh(int n, int[] max, int ignore)
    {
        if (x.indice != ignore)
           max[0] = Math.max(x.indice, max[0]);
        if (x.indice != ignore && x.indice == n) {
            t.absoluteFresh(n, max, ignore);
            if (max[0] == 114)
                max[0] = 115;
            return max[0]+1;
        }
        else {
            return t.absoluteFresh(n,max,ignore);
        }
    }
    
    public Tipo esRedex()
    {
        return new Tipo(false,false);
    }
    
     public Tipo esRedexFinal()
    {
        return new Tipo(false,false,false);
    }
    
    public Redex buscarRedexIzq(Term contexto,boolean p)
    {
        return t.buscarRedexIzq(this,false);
    }
    
    public Redex buscarRedexIzqFinal(Term contexto,boolean p)
    {
        return t.buscarRedexIzqFinal(this,false);
    }
    
    public Term invBraBD(Var x)
    {
        return this;
    }
    
    public Term invBD()
    {
        Term term = new Bracket(x,t.invBD());
        term.alias = this.alias;
        return term;
    }
    
    public Term invBDOneStep()
    {
        return new Bracket(x,t.invBDOneStep());
    }
    
    @Override
    public Term etaReduc() {
        if (t instanceof Bracket && ((Bracket)t).t instanceof App &&
            ((App)((Bracket)t).t).q.equals(x) && ((App)((Bracket)t).t).p instanceof App && 
              ((App)((App)((Bracket)t).t).p).q.equals(((Bracket)t).x) 
           )
            return ((App)((App)((Bracket)t).t).p).p;
        Term aux = t.etaReduc();
        if (aux instanceof App && ((App)aux).q.equals(x))
            return ((App)aux).p;
        else
            return new Bracket(x, aux);
    }
    
    public String toStringAll()
    {   
        if(t.alias == null)
            return "(\\lambda "+x.toStringAll()+"."+t.toString()+")";
        else{
            return "(\\lambda "+x.toStringLaTeXFinal(null)+"."+t.alias +")";
            //return "(\\lambda "+x.toString()+"."+t.alias.split("@")[0].replace("_", "\\_") +")";
        }
    }
    
    @Override
    public boolean usesHypothesis(Term h) {
        return t != null && t.usesHypothesis(h);
    }

    @Override
    public boolean containsAnyHypothesis() {
        return t != null && t.containsAnyHypothesis();
    }

    @Override
    public String toStringLaTeX(SymbolRegistry s,String numTeo,List transOp)
    {
        if(t.alias == null) {
            //FALTA IMPLEMENTAR FINAL
            return t.toStringLaTeX(s,"",null);
            //return t.toStringInf(s,numTeo);
        }
        else {
            return t.alias ;
            //return t.alias;
        }//.split("@")[0].replace("_", "\\_") +")";
    }
    
    @Override
    public String toStringLaTeXLabeled(SymbolRegistry s,int z, Term t, String appPosition, List<Term> leibniz, 
                                     List<String> l2, Id id, int nivel){
        return this.t.toStringLaTeXLabeled(s, z, t, appPosition+"("+this.hashCode()+")", leibniz, l2, id, nivel);
        /*
        id.id++;
        leibniz.add(t.leibniz(z, this));
        l2.add(l2.remove(0)+id.id+",");
        if(t.alias == null) {
            //FALTA IMPLEMENTAR FINAL
            return "\\cssId{"+(id.id-1)+"}{\\class{"+nivel+" terminoClick}{(\\lambda "+x.toStringLaTeXFinal(null)+"."+t.toStringLaTeXFinal(null)+")}}";
        }
        else {
            return "\\cssId{"+(id.id-1)+"}{\\class{"+nivel+" terminoClick}{(\\lambda "+x.toStringLaTeXFinal(null)+"."+t.alias +")}}";
        }
        */
    }
    
    @Override
    public String toStringFormatC(SymbolRegistry s, String pos, int id, String rootId)
    {
        //char ascii = (char) x.indice; 
        //return "(\\lambda "+ascii+"."+t.toStringFormatC(s,pos,id,rootId)+")";
        return t.toStringFormatC(s,pos,id,rootId);
    }
    
    @Override
    public String toStringLaTeXWithInputs(SymbolRegistry s, String position, String rootId) {
        //char ascii = (char) x.indice; 
        //return "(E^{"+ascii+"}:"+t.toStringLaTeXWithInputs(s,position,rootId)+")";
        return t.toStringLaTeXWithInputs(s,position,rootId);
    }
    
    @Override
    public ToString toStringAbrv(ToString toString)
    {
        if(t.alias == null)
        {
            t.toStringAbrvFinal(toString);
            toString.term= "(\\lambda "+x.toString()+"."+toString.term+")";
            return toString;
        }
        else
        {
            toString.setNuevoAlias(t.alias, t);
            toString.term="(\\lambda "+x.toString()+"."+toString.term+")";
            return toString;
        }
        
    }
    
    @Override
    public ToString toStringLaTeXAbrv(ToString toString,SymbolRegistry s, AbbreviationRegistry p,String nTeo,List transOp)
    {
        if(t.alias == null)
        {
            t.toStringLaTeXAbrvFinal(toString,s,p,nTeo,transOp);
            //toString.term= "(\\lambda "+x.toStringLaTeX(s,"")+"."+toString.term+")";
            return toString;
        }
        else
        {
            toString.setNuevoAlias(t.alias, t);
            //toString.term="(\\lambda "+x.toStringLaTeX(s,"")+"."+toString.term+")";
            return toString;
        }
        
    }
    
    public ToString toStringAbrvV1(ToString toString)
    {
        if(t.alias == null)
        {
            t.toStringAbrvFinalV1(toString);
            toString.term= "(\\lambda "+x.toString()+"."+toString.term+")";
            return toString;
        }
        else
        {
            toString.setNuevoAliasV1(t.alias, t);
            toString.term="(\\lambda "+x.toString()+"."+toString.term+")";
            return toString;
        }
        
    }
    
    public String toStringType(String v) {
        return "NULL";
    }
    
    public String printType() {
        return "";
    }

    @Override
    public boolean equals(Object obj) {
        if (obj == null) {
            return false;
        }
        if (getClass() != obj.getClass()) {
            return false;
        }
        final Bracket other = (Bracket) obj;
        if (this.x != other.x && (this.x == null || !this.x.equals(other.x))) {
            return false;
        }
        if (this.t != other.t && (this.t == null || !this.t.equals(other.t))) {
            return false;
        }
        return true;
    }
    
    @Override
    protected Object clone() throws CloneNotSupportedException{
        Term term=new Bracket(x,(Term)t.clone());
        term.alias=this.alias;
        return term;
    }

    @Override
    public Term sustParall(List<Var> Vars, List<Term> varsTerm) {
        ArrayList<Var> aux = new ArrayList<Var>();
        ArrayList<Term> aux2 = new ArrayList<Term>();
        int i = 0;
        for (Iterator<Var> it = Vars.iterator(); it.hasNext();) {
            Var var = it.next();
            if (!(var.occur(x))) {
                aux.add(var);     
                aux2.add(varsTerm.get(i));
            } 
            i++;
        }
        if (aux.size() != 0) {
            return new Bracket((Var) x,t.sustParall(aux, aux2));
        }else{
            return this;
        }
    }
    
    @Override
    public Term inverseVars() {
       return new Bracket(new Var(-x.indice),t.inverseVars());   
    }
    
    @Override     
    public void freeVars(int[] set) {
        if (x.indice >= 65 && x.indice <= 122 && set[x.indice-65] == 0) {//(!set.contains(x)) 
          t.freeVars(set);
          set[x.indice-65] = 0; // set.remove(x);
        } else 
          t.freeVars(set);
    }
    
    @Override     
    public void freeVars(int[] set, int[] visitNum) {
        if (x.indice >= 65 && x.indice <= 122 && set[x.indice-65] == 0) {//(!set.contains(x)) 
          t.freeVars(set, visitNum);
          set[x.indice-65] = 0; // set.remove(x);
        } else 
          t.freeVars(set, visitNum);
    }
    
    @Override
    public String stFreeVarsWithAnyIndex(String st) {
        return st;
    }
    
    @Override
    public void boundVars(String[] vars) {
        vars[0] = (vars[0].equals("")?"":vars[0]+",")+(char)x.indice;
        t.boundVars(vars);
    }
    
    @Override
    public Term replaceConstByVars() {
        return null;
    }
    
    @Override
    public Term abstractEq(Term[] varTypes) {
        return null;
    }

    @Override
    public Term checkApp() {
        
        return this;
    }
    
    @Override
    public String aliases(String position) {

            return "";
    }
    
    @Override
    public String getType(HashMap<Integer, String> D, SymbolRegistry SymbolRegistry) throws TypeVerificationException {
        String type_t = t.checkType(D, SymbolRegistry, "*");
        return type_t;
    }
    
    @Override
    public String checkType(HashMap<Integer, String> D, SymbolRegistry SymbolRegistry, String expected) throws TypeVerificationException {
        Term aux = this;
        List<Var> vars = new ArrayList<>();
        while (aux instanceof Bracket) {
            vars.add(((Bracket) aux).x);
            aux = ((Bracket) aux).t;
        }
        
        String[] expected_split;
        
        if (expected.equals("*")) {
            expected_split = new String[vars.size()+1];
            for (int i=0; i < expected_split.length; i++)
                expected_split[i] = "*";
        }
        else {
            expected_split = SymbolDef.splitTipo(expected);
        }
        
        if (expected_split.length-1 != vars.size()) {
            throw new TypeVerificationException(new org.calclogic.kernel.diagnostics.KernelError.ArityMismatch(
                "Quantifier (" + expected + ")", expected_split.length - 1, vars.size(), String.valueOf(this)));
        }
        
        HashMap<Integer, String> localD = new HashMap<>(D);
        for (Var v : vars) {
            localD.remove(v.indice);
        }
        expected_split[expected_split.length-1] = aux.checkType(localD, SymbolRegistry, expected_split[expected_split.length-1]);
        
        int i = 0;
        for (Var v: vars) {
            expected_split[i] = v.checkType(localD, SymbolRegistry, expected_split[i]);
            i++;
        }
        for (Var v : vars) {
            localD.remove(v.indice);
        }
        D.putAll(localD);
        
        return SymbolDef.joinTipo(expected_split);
    }
}

