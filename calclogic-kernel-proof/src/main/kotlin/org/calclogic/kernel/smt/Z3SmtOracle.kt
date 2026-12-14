package org.calclogic.kernel.smt

import org.calclogic.kernel.lambdacalculo.Term
import org.calclogic.kernel.spi.SymbolRegistry
import java.io.BufferedReader
import java.io.InputStreamReader
import java.io.OutputStreamWriter
import java.nio.charset.StandardCharsets
import java.util.concurrent.TimeUnit

/**
 * External Z3 SMT solver oracle communicating over stdin/stdout using SMT-LIB2.
 *
 * Safe by design: never constructs a `TypedTerm`, runs with a hard timeout,
 * and degrades gracefully to [SmtResult.SolverUnavailable] if `z3` is not installed.
 */
class Z3SmtOracle @JvmOverloads constructor(
    private val z3Executable: String = "z3",
    private val timeoutMs: Long = 3000L,
    private val useIntArithmetic: Boolean = false
) : SmtOracle {

    override fun checkValidity(
        goal: Term,
        hypotheses: List<Term>,
        symbols: SymbolRegistry
    ): SmtResult {
        val start = System.currentTimeMillis()
        val translation = try {
            SmtLib2Translator.buildRefutationScript(goal, hypotheses, symbols, useIntArithmetic)
        } catch (e: Exception) {
            return SmtResult.Unknown("Translation failed: ${e.message}", "z3")
        }

        val process = try {
            ProcessBuilder(z3Executable, "-in", "-smt2")
                .redirectErrorStream(true)
                .start()
        } catch (e: Exception) {
            return SmtResult.SolverUnavailable("Could not launch '$z3Executable': ${e.message}")
        }

        return try {
            OutputStreamWriter(process.outputStream, StandardCharsets.UTF_8).use { writer ->
                writer.write(translation.script)
                writer.flush()
            }

            val finished = process.waitFor(timeoutMs, TimeUnit.MILLISECONDS)
            if (!finished) {
                process.destroyForcibly()
                return SmtResult.Unknown("Z3 timed out after ${timeoutMs}ms", "z3")
            }

            val output = BufferedReader(InputStreamReader(process.inputStream, StandardCharsets.UTF_8)).use { it.readText() }
            val elapsed = System.currentTimeMillis() - start
            val firstLine = output.lineSequence().map { it.trim() }.firstOrNull { it.isNotEmpty() } ?: ""

            when (firstLine) {
                "unsat" -> SmtResult.Valid("z3", elapsed)
                "sat" -> {
                    val rawModel = output.substringAfter("sat").trim()
                    val parsed = parseSimpleModel(rawModel)
                    SmtResult.Counterexample(parsed, rawModel, "z3", elapsed)
                }
                "unknown" -> SmtResult.Unknown("Z3 returned unknown", "z3")
                else -> SmtResult.Unknown("Unexpected Z3 output: $firstLine", "z3")
            }
        } catch (e: Exception) {
            SmtResult.Unknown("Z3 invocation error: ${e.message}", "z3")
        } finally {
            if (process.isAlive) process.destroyForcibly()
        }
    }

    companion object {
        private val DEFINE_FUN_REGEX = Regex("""\(define-fun\s+([^\s()]+)\s+\(\)\s+[^\s()]+\s+(\([^()]+\)|[^\s()]+)\)""")

        fun parseSimpleModel(rawModel: String): Map<String, String> {
            val map = LinkedHashMap<String, String>()
            for (m in DEFINE_FUN_REGEX.findAll(rawModel)) {
                map[m.groupValues[1].trim()] = m.groupValues[2].trim()
            }
            return map
        }
    }
}
