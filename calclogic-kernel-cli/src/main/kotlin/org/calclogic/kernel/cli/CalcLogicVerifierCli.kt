package org.calclogic.kernel.cli

import org.calclogic.kernel.lambdacalculo.Term
import org.calclogic.kernel.parse.CombUtilities
import org.calclogic.kernel.spi.InMemoryTheoryContext
import org.calclogic.kernel.spi.KernelContextHolder
import java.io.File
import kotlin.system.exitProcess

data class VerificationFailure(
    val solution: DumpSolution,
    val reason: String
)

data class DumpVerificationReport(
    val totalProofs: Int,
    val verifiedCount: Int,
    val failures: List<VerificationFailure>,
    val elapsedMs: Long
) {
    val allPassed: Boolean get() = failures.isEmpty()
}

/**
 * Standalone headless verifier for CalcLogic derivation trees.
 *
 * Usage:
 *   --verify-dump <path/to/dump.sql>   Verify every solved proof in a CalcLogic SQL dump
 *   --verify-term <combinator-proof>   Verify a single derivation tree term in core logic
 *   --help                             Show usage information
 */
object CalcLogicVerifierCli {

    fun verifyDump(sqlFile: File): DumpVerificationReport {
        val start = System.currentTimeMillis()
        val loaded = SqlDumpLoader.load(sqlFile)
        val failures = mutableListOf<VerificationFailure>()
        var verified = 0

        KernelContextHolder.withContext(loaded.context) {
            for (sol in loaded.solvedProofs) {
                try {
                    val proofTerm: Term? = CombUtilities.getTerm(
                        sol.proofString,
                        sol.userLogin,
                        loaded.context.symbols
                    )
                    if (proofTerm == null) {
                        failures.add(VerificationFailure(sol, "Parser returned null for proof term"))
                        continue
                    }

                    val provenType = proofTerm.type()
                    if (provenType == null) {
                        failures.add(VerificationFailure(sol, "proofTerm.type() returned null"))
                        continue
                    }

                    // Check that no open hypothesis remains undischarged
                    if (proofTerm.containsAnyHypothesis()) {
                        failures.add(VerificationFailure(sol, "Undischarged hypothesis remains in proof term"))
                        continue
                    }

                    // Compare proven type against expected theorem statement (modulo alpha/De Bruijn equality)
                    val expectedTerm = CombUtilities.getTerm(
                        sol.expectedCombinator,
                        sol.userLogin,
                        loaded.context.symbols
                    )
                    if (expectedTerm != null) {
                        val provenNorm = provenType.traducBD()
                        val expectedNorm = expectedTerm.traducBD()
                        if (provenNorm != expectedNorm) {
                            failures.add(
                                VerificationFailure(
                                    sol,
                                    "Type mismatch: proven=${provenType} vs expected=${expectedTerm}"
                                )
                            )
                            continue
                        }
                    }

                    verified++
                } catch (t: Throwable) {
                    failures.add(
                        VerificationFailure(
                            sol,
                            "${t.javaClass.simpleName}: ${t.message ?: "(no message)"}"
                        )
                    )
                }
            }
        }

        val elapsed = System.currentTimeMillis() - start
        return DumpVerificationReport(
            totalProofs = loaded.solvedProofs.size,
            verifiedCount = verified,
            failures = failures,
            elapsedMs = elapsed
        )
    }

    fun verifyTerm(proofString: String): Term {
        val ctx = InMemoryTheoryContext(includeCoreDefaults = true)
        return KernelContextHolder.withContext(ctx) {
            val term = CombUtilities.getTerm(proofString, "cli", ctx.symbols)
                ?: throw IllegalArgumentException("Could not parse proof term: $proofString")
            val provenType = term.type()
                ?: throw IllegalStateException("Proof term has no valid type: $proofString")
            if (term.containsAnyHypothesis()) {
                throw IllegalStateException("Proof term contains undischarged hypotheses")
            }
            provenType
        }
    }

    @JvmStatic
    fun main(args: Array<String>) {
        if (args.isEmpty() || args[0] == "--help" || args[0] == "-h") {
            println("CalcLogic Kernel CLI Verifier")
            println("  --verify-dump <file.sql>    Verify all solved derivation trees in a CalcLogic pg_dump")
            println("  --verify-term <proofTerm>   Verify a single derivation tree term in core logic")
            return
        }

        when (args[0]) {
            "--verify-dump" -> {
                if (args.size < 2) {
                    System.err.println("Missing path to SQL dump file.")
                    exitProcess(2)
                }
                val file = File(args[1])
                val report = verifyDump(file)
                println("Verified ${report.verifiedCount}/${report.totalProofs} proofs in ${report.elapsedMs} ms.")
                if (!report.allPassed) {
                    System.err.println("Failures (${report.failures.size}):")
                    report.failures.take(20).forEach { f ->
                        System.err.println(
                            "  [sol=${f.solution.solutionId}, theo=${f.solution.theoremNumber}, user=${f.solution.userLogin}] ${f.reason}"
                        )
                    }
                    exitProcess(1)
                }
            }
            "--verify-term" -> {
                if (args.size < 2) {
                    System.err.println("Missing proof term argument.")
                    exitProcess(2)
                }
                val proven = verifyTerm(args[1])
                println("OK: $proven")
            }
            else -> {
                System.err.println("Unknown option: ${args[0]}")
                exitProcess(2)
            }
        }
    }
}
