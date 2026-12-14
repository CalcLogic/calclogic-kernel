package org.calclogic.kernel.proof

import org.calclogic.kernel.lambdacalculo.App
import org.calclogic.kernel.lambdacalculo.Bracket
import org.calclogic.kernel.lambdacalculo.Const
import org.calclogic.kernel.lambdacalculo.Sust
import org.calclogic.kernel.lambdacalculo.Term
import org.calclogic.kernel.lambdacalculo.TypedA
import org.calclogic.kernel.lambdacalculo.TypedApp
import org.calclogic.kernel.lambdacalculo.TypedI
import org.calclogic.kernel.lambdacalculo.TypedL
import org.calclogic.kernel.lambdacalculo.TypedM
import org.calclogic.kernel.lambdacalculo.Var
import org.calclogic.kernel.parse.CombUtilities
import org.calclogic.kernel.spi.InMemoryTheoryContext
import org.calclogic.kernel.spi.KernelContextHolder
import org.calclogic.kernel.spi.SymbolDef
import org.calclogic.kernel.spi.TheoremRef
import org.junit.jupiter.api.Assertions.assertEquals
import org.junit.jupiter.api.Assertions.assertFalse
import org.junit.jupiter.api.Assertions.assertNotNull
import org.junit.jupiter.api.Test

/**
 * End-to-end test for Direct Method (`EE DS`) on term equality `AT.2 : 3 = 1 + 2`
 * using `A.3 : a + b = b + a` and `AT.10 : 3 = 2 + 1`.
 */
class TermEqualityDirectMethodTest {

    @Test
    fun `Direct Method (EE DS) proves term equality AT_2 (3 = 1 + 2) from A_3 and AT_10`() {
        val ctx = InMemoryTheoryContext(includeCoreDefaults = true)
        ctx.registerSymbol(SymbolDef(43, "t", "1", 0, false, theoryId = 2))
        ctx.registerSymbol(SymbolDef(44, "t", "2", 0, false, theoryId = 2))
        ctx.registerSymbol(SymbolDef(45, "t", "3", 0, false, theoryId = 2))
        ctx.registerSymbol(SymbolDef(55, "t->t->t", "+", 2, true, theoryId = 2))

        // AT.10 : [3 =_0 2 + 1]
        ctx.registerTheorem(
            TheoremRef(
                number = "AT.10",
                name = "",
                combinatorStatement = "= (c_{55} c_{43} c_{44}) c_{45}",
                variables = ";",
                isAxiom = true,
                isProved = true,
                theoryId = 2
            )
        )
        // A.3 : [a + b =_0 b + a]
        val a = Var(97)
        val b = Var(98)
        val plus = Const(55, "c_{55}", "t->t->t")
        val a3Comb = App(App(Const(0, "=", "x0->x0->p"), App(App(plus, a), b)), App(App(plus, b), a))
            .abstractEq(null).traducBD().toString()
        ctx.registerTheorem(
            TheoremRef(
                number = "A.3",
                name = "Commutativity of +",
                combinatorStatement = a3Comb,
                variables = ";a,b",
                isAxiom = true,
                isProved = true,
                theoryId = 2
            )
        )
        // Reflexivity of c_{15}: [x =_{15} x = T]
        ctx.registerTheorem(
            TheoremRef(
                number = "R.1",
                name = "Reflexivity of =",
                combinatorStatement = "= (\\Phi_{K} T) (\\Phi_{(b,)} c_{15})",
                variables = ";x",
                isAxiom = true,
                isProved = true,
                theoryId = 2
            )
        )
        // Leibniz for c_{15} (3.84.a): [e =_{15} f => (E.e ≡ E.f)]
        ctx.registerTheorem(
            TheoremRef(
                number = "3.84.a",
                name = "Leibniz for =",
                combinatorStatement = "= (\\Phi_{K} (\\Phi_{K} (\\Phi_{K} T))) (\\Phi_{c(ccb,)} c_{15} c_{1} (\\Phi_{(bbb,b)} c_{2}) \\Phi_{(cbbb,b)})",
                variables = ";E,e,f",
                isAxiom = true,
                isProved = true,
                theoryId = 1
            )
        )

        KernelContextHolder.withContext(ctx) {
            val at2Formula = CombUtilities.getTerm("= (c_{55} c_{44} c_{43}) c_{45}", "t", ctx.symbols)!!

            // Step 1: EE lifts [3 =_0 1 + 2] to [(3 =_{15} 1 + 2) = T]
            val ee = EqualityToEqualityOperatorImpl().apply {
                setSymbolRegistry(ctx.symbols)
                setTheoremRegistry(ctx.theorems)
            }
            val subFormula = ee.initFormula(at2Formula, null, "t")

            // Step 2: One inference step with A.3 [a,b := 1,2] and E^z : 3 =_{15} z
            val one = Const(43, "c_{43}", "t")
            val two = Const(44, "c_{44}", "t")
            val three = Const(45, "c_{45}", "t")
            val eq15 = Const(15, "c_{15}", "t->t->p")
            val a3 = CombUtilities.getTerm("A^{$a3Comb}", "t", ctx.symbols)!!
            val instA3 = TypedApp(
                TypedI(Sust(ArrayList(listOf(Var(97), Var(98))), ArrayList<Term>(listOf(one, two)))),
                a3
            ) // [1 + 2 =_0 2 + 1]
            val z = Var(122)
            val stepProof = TypedApp(TypedL(Bracket(z, App(App(eq15, z), three))), instA3)
            // stepProof proves [(3 =_{15} 1 + 2) =_0 (3 =_{15} 2 + 1)]

            // Step 3: DS closes [(3 =_{15} 1 + 2) = T] using AT.10
            val ds = DirectMethodFromStatementImpl().apply {
                setSymbolRegistry(ctx.symbols)
                setTheoremRegistry(ctx.theorems)
            }
            val dsClosed = ds.finishedBaseMethodProof(subFormula, stepProof, "t", ctx.theorems, ctx.symbols)
            assertNotNull(dsClosed.type(), "DS must close [(3 =_{15} 1 + 2) = T]")
            assertEquals(subFormula.traducBD(), dsClosed.type().traducBD(), "DS must prove [(3 =_{15} 1 + 2) = T]")

            // Step 4: EE closes [3 =_0 1 + 2] via TypedM(10, ...)
            val eeClosed = ee.finishedLinearRecursiveMethodProof("t", at2Formula, dsClosed)
            assertNotNull(eeClosed.type(), "EE must close [3 =_0 1 + 2]")
            assertFalse(eeClosed.containsAnyHypothesis())
            assertEquals(at2Formula.traducBD(), eeClosed.type().traducBD(), "EE must prove [3 =_0 1 + 2]")
        }
    }
}
