package org.calclogic.kernel.parse;

import org.calclogic.kernel.lambdacalculo.Phi;
import org.antlr.v4.runtime.CharStream;
import org.antlr.v4.runtime.CharStreams;
import org.antlr.v4.runtime.CommonTokenStream;
//import org.springframework.stereotype.Component;
import org.calclogic.kernel.diagnostics.KernelError;
import org.calclogic.kernel.lambdacalculo.Term;
import org.calclogic.kernel.lambdacalculo.TypeVerificationException;
import org.calclogic.kernel.spi.SymbolRegistry;

/**
* @author jean 11-05-2020
*/

public class CombUtilities {
	
	public static Term getTerm(String input, String usr, SymbolRegistry s) {
		
		// Feed the argument to the parser
		CharStream in = CharStreams.fromString(input);
		
		// Define the lexer for the input and edit its way of catching error
		CombLexer lexer = new CombLexer(in);
		lexer.removeErrorListeners();
		lexer.addErrorListener(ThrowingErrorListener.INSTANCE);
		
		// Generate tokens for the parser
		CommonTokenStream tokens = new CommonTokenStream(lexer);
		
		// Define the parser for the tokens and edit its way of catching error
		CombParser parser = new CombParser(tokens);
		parser.removeErrorListeners();
		parser.addErrorListener(ThrowingErrorListener.INSTANCE);
		
		// get the value of the parser 
                
		Term t = null;
                if (s != null) {
                    Phi.stInd = 1;
                }//Phi.stInd = 1;
                    t = parser.start_rule(usr,s).value;
                    //if (t instanceof Phi) ((Phi)t).computeType();
		return t;
	}

	/**
	 * Strict entry point (Audit L3): parses a combinator term and throws a structured
	 * {@link TypeVerificationException} ({@code E_PARSE}) instead of returning {@code null}
	 * when the parser rejects the input or encounters an internal verification failure.
	 */
	public static Term getTermOrThrow(String input, String usr, SymbolRegistry s) throws TypeVerificationException {
		Term t;
		try {
			t = getTerm(input, usr, s);
		} catch (RuntimeException e) {
			throw new TypeVerificationException(new KernelError.ParseError(e.getMessage() != null ? e.getMessage() : e.getClass().getSimpleName()));
		}
		if (t == null) {
			throw new TypeVerificationException(new KernelError.ParseError("Combinator parser returned null for input: " + input));
		}
		return t;
	}
}
