package org.calclogic.kernel.smt

import org.calclogic.kernel.lambdacalculo.App
import org.calclogic.kernel.lambdacalculo.Const
import org.calclogic.kernel.lambdacalculo.Term
import org.calclogic.kernel.lambdacalculo.Var
import org.calclogic.kernel.spi.InMemoryTheoryContext
import org.calclogic.kernel.spi.SymbolDef
import org.junit.jupiter.api.Assertions.assertEquals
import org.junit.jupiter.api.Assertions.assertTrue
import org.junit.jupiter.api.Test

class SmtOracleTest {

    private fun ctx(): InMemoryTheoryContext = InMemoryTheoryContext(includeCoreDefaults = true).apply {
        registerSymbol(SymbolDef(86, "t->t->t", "+", 2, true, theoryId = 85))
        registerSymbol(SymbolDef(88, "t->t->t", "*", 2, true, theoryId = 85))
        registerSymbol(SymbolDef(89, "t", "0", 0, false, theoryId = 85))
        registerSymbol(SymbolDef(500, "t->t", "f", 1, false, theoryId = 1))
    }

    private fun truthEq(body: Term): Term =
        App(App(Const(0, "=", "x0->x0->p"), Const(-1, "T", "p")), body)

    private fun imp(a: Term, b: Term): Term =
        App(App(Const(2, "c_{2}", "p->p->p"), b), a)

    @Test
    fun builtinPropositionalOracleValidatesTautologyAndFindsCounterexample() {
        val c = ctx()
        val oracle = PropositionalSatOracle()
        val p = Var(112)
        val q = Var(113)

        // Valid: p => (q => p)
        val validRes = oracle.checkValidity(truthEq(imp(p, imp(q, p))), emptyList(), c.symbols)
        assertTrue(validRes is SmtResult.Valid, "Expected Valid, got $validRes")

        // Invalid: (p => q) => (q => p) -> counterexample p=false, q=true
        val invalidRes = oracle.checkValidity(truthEq(imp(imp(p, q), imp(q, p))), emptyList(), c.symbols)
        assertTrue(invalidRes is SmtResult.Counterexample, "Expected Counterexample, got $invalidRes")
        val ce = invalidRes as SmtResult.Counterexample
        assertEquals("false", ce.model["p"])
        assertEquals("true", ce.model["q"])
    }

    @Test
    fun z3OracleChecksPropositionalAndUninterpretedFunctions() {
        val c = ctx()
        val z3 = Z3SmtOracle(useIntArithmetic = false)
        val p = Var(112)
        val q = Var(113)

        // 1. Valid propositional tautology
        val valid = z3.checkValidity(truthEq(imp(p, imp(q, p))), emptyList(), c.symbols)
        assertTrue(valid is SmtResult.Valid, "Expected Z3 Valid, got $valid")

        // 2. Invalid propositional converse
        val invalid = z3.checkValidity(truthEq(imp(imp(p, q), imp(q, p))), emptyList(), c.symbols)
        assertTrue(invalid is SmtResult.Counterexample, "Expected Z3 Counterexample, got $invalid")

        // 3. Uninterpreted function injectivity (f(a) = f(b) => a = b) is FALSE in EUF -> Z3 refutes it!
        val a = Var(97)
        val b = Var(98)
        val f = Const(500, "c_{500}", "t->t")
        val eqTerm = Const(15, "c_{15}", "t->t->p")
        val faEqFb = App(App(eqTerm, App(f, b)), App(f, a))
        val aEqB = App(App(eqTerm, b), a)
        val eufRes = z3.checkValidity(truthEq(imp(faEqFb, aEqB)), emptyList(), c.symbols)
        assertTrue(eufRes is SmtResult.Counterexample, "Expected Z3 EUF counterexample, got $eufRes")
    }

    @Test
    fun z3OracleChecksIntegerArithmeticValidityAndCounterexamples() {
        val c = ctx()
        val z3Int = Z3SmtOracle(useIntArithmetic = true)
        val x = Var(120)
        val y = Var(121)
        val plus = Const(86, "c_{86}", "t->t->t")
        val times = Const(88, "c_{88}", "t->t->t")
        val zero = Const(89, "c_{89}", "t")

        // Valid in Int: x + 0 = x
        val xPlus0 = App(App(Const(0, "=", "x0->x0->p"), x), App(App(plus, zero), x))
        val validArith = z3Int.checkValidity(xPlus0, emptyList(), c.symbols)
        assertTrue(validArith is SmtResult.Valid, "Expected Z3 Valid for x + 0 = x, got $validArith")

        // Invalid in Int: x + y = x * y -> Z3 finds concrete integer counterexample!
        val badArith = App(App(Const(0, "=", "x0->x0->p"), App(App(times, y), x)), App(App(plus, y), x))
        val invalidArith = z3Int.checkValidity(badArith, emptyList(), c.symbols)
        assertTrue(invalidArith is SmtResult.Counterexample, "Expected Z3 Int Counterexample, got $invalidArith")
        assertTrue((invalidArith as SmtResult.Counterexample).model.isNotEmpty())
    }
}
