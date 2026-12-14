package org.calclogic.kernel.lambdacalculo

import org.calclogic.kernel.spi.SymbolRegistry

/**
 * Central TCB sort/type verifier (Audit C1a).
 *
 * Ensures that equations and proof-term derivations constructed programmatically
 * (not only via CombParser) obey CalcLogic's multi-sorted polymorphic type system.
 */
object TcbTypeChecker {

    /**
     * Checks that an equation term `((= R) L)` (possibly abstracted by `Bracket`s
     * or in Broda-Damas combinator form) is well-typed under [symbols].
     */
    @JvmStatic
    @Throws(TypeVerificationException::class)
    fun checkEquationWellTyped(eq: Term?, symbols: SymbolRegistry?) {
        if (eq == null || symbols == null) return
        val eval = eq.evaluar()
        if (eval is App && eval.p is App) {
            val op = (eval.p as App).p
            if (op is Const && op.id == 0) {
                val lhs = eval.q.body()
                val rhs = (eval.p as App).q.body()
                if (rhs.containT() && rhs !is App) {
                    // Truth judgment [P = T]: P must be a proposition ("p")
                    lhs.checkType(HashMap(), symbols, "p")
                } else if (lhs.containT() && lhs !is App) {
                    // Flipped [T = P]: P must be a proposition ("p")
                    rhs.checkType(HashMap(), symbols, "p")
                } else {
                    // General equation [L = R]: L and R must be well-typed with unified sorts
                    App(App(Const(0, "=", "x0->x0->p"), rhs), lhs).getType(symbols)
                }
                return
            }
        }
        eval.getType(symbols)
    }

    /**
     * Checks that an arbitrary object-level term (e.g. Leibniz context or substitution target)
     * is well-typed under [symbols].
     */
    @JvmStatic
    @Throws(TypeVerificationException::class)
    fun checkTermWellTyped(term: Term?, symbols: SymbolRegistry?) {
        if (term == null || symbols == null) return
        term.evaluar().getType(symbols)
    }

    /**
     * Recursively verifies that every node in a derivation tree is well-typed under [symbols].
     */
    @JvmStatic
    @Throws(TypeVerificationException::class)
    fun checkProofTreeWellTyped(proof: Term?, symbols: SymbolRegistry?) {
        if (proof == null || symbols == null) return
        when (proof) {
            is TypedD -> {
                checkEquationWellTyped(proof.type(), symbols)
                checkProofTreeWellTyped(proof.proof, symbols)
            }
            is TypedM -> {
                checkEquationWellTyped(proof.type(), symbols)
                checkProofTreeWellTyped(proof.subProof, symbols)
            }
            is TypedMApp -> {
                checkEquationWellTyped(proof.type(), symbols)
                checkProofTreeWellTyped(proof.proof, symbols)
            }
            is TypedH -> {
                checkEquationWellTyped(proof.type(), symbols)
            }
            is TypedA -> {
                checkEquationWellTyped(proof.type(), symbols)
            }
            is TypedL -> {
                checkTermWellTyped(proof.type(), symbols)
            }
            is TypedI -> {
                val s = proof.type()
                if (s is Sust) {
                    for (t in s.terms) {
                        checkTermWellTyped(t, symbols)
                    }
                }
            }
            is TypedApp -> {
                checkEquationWellTyped(proof.type(), symbols)
                checkProofTreeWellTyped(proof.p, symbols)
                checkProofTreeWellTyped(proof.q, symbols)
            }
        }
    }
}
