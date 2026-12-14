package org.calclogic.kernel.smt

import org.calclogic.kernel.lambdacalculo.Term
import org.calclogic.kernel.spi.SymbolRegistry

/**
 * Advisory result from an SMT counterexample / validity oracle.
 *
 * Strictly outside the TCB: `SmtResult.Valid` NEVER constructs a `TypedTerm` or discharges
 * a kernel goal without a certified derivation tree. Its primary role is fast refutation
 * (`Counterexample`) for human pedagogical feedback and LLM proof-repair loops.
 */
sealed class SmtResult {
    data class Valid(val solverName: String, val elapsedMs: Long) : SmtResult()

    data class Counterexample(
        val model: Map<String, String>,
        val rawModel: String,
        val solverName: String,
        val elapsedMs: Long
    ) : SmtResult()

    data class Unknown(val reason: String, val solverName: String) : SmtResult()

    data class SolverUnavailable(val reason: String) : SmtResult()
}

interface SmtOracle {
    fun checkValidity(
        goal: Term,
        hypotheses: List<Term> = emptyList(),
        symbols: SymbolRegistry
    ): SmtResult
}
