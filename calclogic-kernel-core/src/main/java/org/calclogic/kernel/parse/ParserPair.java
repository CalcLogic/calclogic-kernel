package org.calclogic.kernel.parse;

import org.calclogic.kernel.lambdacalculo.Term;

public class ParserPair
{
    public int symbolId;
    public Term term;

    public ParserPair(int symbol,Term term)
    {
        this.symbolId = symbol;
        this.term = term;
    }
}
