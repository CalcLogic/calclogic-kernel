package org.calclogic.kernel.parse;

import org.antlr.v4.runtime.misc.ParseCancellationException;
import org.calclogic.kernel.lambdacalculo.App;
import org.calclogic.kernel.lambdacalculo.Const;
import org.calclogic.kernel.lambdacalculo.Term;
import org.calclogic.kernel.lambdacalculo.Var;

/**
 * Recursive-descent parser for CalcLogic type signatures supporting:
 * - Legacy sorts (`p`, `t`, `b`, `*`)
 * - Polymorphic type variables (`x0`, `x1`, ...)
 * - Arbitrary multi-sorted theory sorts (`Scalar`, `Vec`, `Real`, `Nat`, `Prog`, `Obj`, `Mor`, ...)
 * - Right-associative function arrows (`A -> B -> C`) and parentheses (`(A -> B) -> C`)
 *
 * Produces the exact same `Term` AST (`Const("->")`, `Const(sort)`, `Var(idx)`) as the legacy `Type.g4` parser.
 */
public class TypeUtilities {

    public static Term getTerm(String input) {
        if (input == null || input.trim().isEmpty()) {
            throw new ParseCancellationException("Empty type signature");
        }
        ParserState st = new ParserState(input);
        Term result = st.parseArrow();
        st.skipWs();
        if (!st.eof()) {
            throw new ParseCancellationException("Unexpected character '" + st.peek() + "' at position " + st.pos + " in type: " + input);
        }
        return result;
    }

    private static final class ParserState {
        final String s;
        int pos = 0;

        ParserState(String s) {
            this.s = s;
        }

        boolean eof() {
            return pos >= s.length();
        }

        char peek() {
            return s.charAt(pos);
        }

        void skipWs() {
            while (!eof() && Character.isWhitespace(s.charAt(pos))) {
                pos++;
            }
        }

        Term parseArrow() {
            Term left = parseAtom();
            skipWs();
            if (pos + 1 < s.length() && s.charAt(pos) == '-' && s.charAt(pos + 1) == '>') {
                pos += 2;
                Term right = parseArrow(); // right-associative
                return new App(new App(new Const("->"), right), left);
            }
            return left;
        }

        Term parseAtom() {
            skipWs();
            if (eof()) {
                throw new ParseCancellationException("Unexpected end of type signature: " + s);
            }
            char c = peek();
            if (c == '(') {
                pos++;
                Term inner = parseArrow();
                skipWs();
                if (eof() || peek() != ')') {
                    throw new ParseCancellationException("Unclosed '(' in type signature: " + s);
                }
                pos++;
                return inner;
            }
            if (c == '*') {
                pos++;
                return new Const("*");
            }
            if (Character.isLetter(c) || c == '_') {
                int start = pos;
                while (!eof() && (Character.isLetterOrDigit(s.charAt(pos)) || s.charAt(pos) == '_')) {
                    pos++;
                }
                String ident = s.substring(start, pos);
                // Polymorphic type variable: x0, x1, x2, ...
                if (ident.length() >= 2 && ident.charAt(0) == 'x' && isAllDigits(ident, 1)) {
                    return new Var(Integer.parseInt(ident.substring(1)));
                }
                return new Const(ident);
            }
            throw new ParseCancellationException("Unexpected token '" + c + "' at position " + pos + " in type: " + s);
        }

        private static boolean isAllDigits(String str, int from) {
            for (int i = from; i < str.length(); i++) {
                if (!Character.isDigit(str.charAt(i))) return false;
            }
            return from < str.length();
        }
    }
}
