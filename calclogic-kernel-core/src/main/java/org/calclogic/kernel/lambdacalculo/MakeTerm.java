/*
 * To change this template, choose Tools | Templates
 * and open the template in the editor.
 */
 package org.calclogic.kernel.lambdacalculo;

import org.calclogic.kernel.spi.AbbreviationKey;
import org.calclogic.kernel.parse.IsNotInDBException;
import org.calclogic.kernel.parse.TermLexer;
import org.calclogic.kernel.parse.TermBaseListener;
import org.calclogic.kernel.parse.TermParser;
import org.calclogic.kernel.spi.SymbolRegistry;
import org.calclogic.kernel.spi.AbbreviationRegistry;
import java.util.ArrayList;
import org.antlr.v4.runtime.CharStream;
import org.antlr.v4.runtime.CharStreams;
import org.antlr.v4.runtime.CommonTokenStream;
import org.antlr.v4.runtime.RecognitionException;

/**
 *
 * @author shamuel
 */
public class MakeTerm {

    public MakeTerm() {
    }
    
    public Term makeTerm(String str){
        AbbreviationKey terminoid = new AbbreviationKey("", "admin");
        AbbreviationRegistry terminoManager = null;
        SymbolRegistry SymbolRegistry = null;
        CharStream in = CharStreams.fromString(str);
        TermLexer lexer = new TermLexer(in);
        CommonTokenStream tokens = new CommonTokenStream(lexer);
        TermParser parser = new TermParser(tokens);
        parser.addParseListener(new TermBaseListener());
        Term term;
               
        try{  
            String[] boundVars = {""};
            term = parser.start_rule(terminoid,terminoManager,SymbolRegistry,boundVars).value; 
            return term;
        }
        catch(IsNotInDBException e)
        {
            String hdr = parser.getErrorHeader(e);
            String msg = e.getMessage(); //parser.getErrorMessage(e, TermParser.tokenNames);
        }
        catch(RecognitionException e)
        {
            String hdr = parser.getErrorHeader(e);
            String msg = e.getMessage(); //parser.getErrorMessage(e, TermParser.tokenNames);
        }  
        return null;
    }
    
    public Term makeCuant(String str){
/*        TerminoId terminoid = null;
        TerminoManager terminoManager = null;
        ANTLRStringStream in = new ANTLRStringStream(str);
        //TermLexer lexer = new TermLexer(in);
        FOSchemeLexer lexer = new FOSchemeLexer(in);
        CommonTokenStream tokens = new CommonTokenStream(lexer);
        //TermParser parser = new TermParser(tokens);
        FOSchemeParser parser = new FOSchemeParser(tokens);
        Term term;
               
        try{  
            term = parser.start_rule(terminoid,terminoManager).value; 
            return term;
        }
        catch(IsNotInDBException e)
        {
            String hdr = parser.getErrorHeader(e);
            String msg = parser.getErrorMessage(e, TermParser.tokenNames);
        }
        catch(RecognitionException e)
        {
            String hdr = parser.getErrorHeader(e);
            String msg = parser.getErrorMessage(e, TermParser.tokenNames);
        }  */
        return null;
    }
    
    public ArrayList<Object> makeInsta(String str){
        AbbreviationKey terminoid = null;
        AbbreviationRegistry terminoManager = null;
        SymbolRegistry SymbolRegistry = null;
        CharStream in = CharStreams.fromString(str);
        TermLexer lexer = new TermLexer(in);
        CommonTokenStream tokens = new CommonTokenStream(lexer);
        TermParser parser = new TermParser(tokens);
        parser.addParseListener(new TermBaseListener());
        ArrayList<Object> listObj;
               
        try{  
            String[] boundVars = {""};
            listObj = parser.instantiate(terminoid,terminoManager,SymbolRegistry,boundVars).value; 
            return listObj;
        }
        catch(IsNotInDBException e)
        {
            String hdr = parser.getErrorHeader(e);
            String msg = e.getMessage(); //parser.getErrorMessage(e, TermParser.tokenNames);
        }
        catch(RecognitionException e)
        {
            String hdr = parser.getErrorHeader(e);
            String msg = e.getMessage(); //parser.getErrorMessage(e, TermParser.tokenNames);
        }  
        return null;
    }
    
    public Term makeApp(String izq, String der){      
        MakeTerm mk = new MakeTerm();
        Term v = mk.makeTerm(izq);
        Term v1 = mk.makeTerm(der);
        Term tty =  new App(new App(new Const("\\equiv"),v1), v);
        return tty;
    }
    
 
}
