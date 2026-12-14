package org.calclogic.kernel.cli

import org.calclogic.kernel.spi.InMemoryTheoryContext
import org.calclogic.kernel.spi.SymbolDef
import org.calclogic.kernel.spi.TheoremRef
import java.io.File
import java.nio.charset.StandardCharsets

data class DumpSolution(
    val solutionId: Int,
    val resuelveId: Int,
    val theoremId: Int,
    val theoremNumber: String,
    val theoremName: String,
    val userLogin: String,
    val theoryId: Int,
    val expectedCombinator: String,
    val proofString: String,
    val methodString: String
)

data class LoadedDump(
    val context: InMemoryTheoryContext,
    val theories: Map<Int, String>,
    val symbolsCount: Int,
    val theoremsCount: Int,
    val solvedProofs: List<DumpSolution>
)

/**
 * Zero-database loader for PostgreSQL `pg_dump` files produced from CalcLogic's `userdb` schema
 * (e.g. `dbSetTheoryArithmetic.sql`, `calclogicSepDic24.sql`).
 *
 * Parses `COPY userdb.<table> (...) FROM stdin;` blocks directly into an [InMemoryTheoryContext]
 * so every stored derivation tree can be kernel-verified offline without PostgreSQL or Tomcat.
 */
object SqlDumpLoader {

    private data class TeoremaRow(
        val id: Int,
        val enunciado: String,
        val esquema: Boolean,
        val pureCombsTheoId: Int?,
        val constList: List<Int>
    )

    private data class ResuelveRow(
        val id: Int,
        val nombreTeorema: String,
        val numeroTeorema: String,
        val resuelto: Boolean,
        val loginUsuario: String,
        val teoremaId: Int,
        val variables: String,
        val teoriaId: Int
    )

    private data class SolucionRow(
        val id: Int,
        val resuelveId: Int,
        val resuelto: Boolean,
        val demostracion: String,
        val metodo: String
    )

    fun load(sqlFile: File): LoadedDump {
        require(sqlFile.exists() && sqlFile.isFile) { "SQL dump file not found: ${sqlFile.absolutePath}" }

        val ctx = InMemoryTheoryContext(includeCoreDefaults = true)
        val theories = LinkedHashMap<Int, String>()
        val includes = mutableListOf<Pair<Int, Int>>()
        val pureCombs = HashMap<Int, String>()
        val teoremas = HashMap<Int, TeoremaRow>()
        val resuelves = HashMap<Int, ResuelveRow>()
        val soluciones = mutableListOf<SolucionRow>()
        var symbolsCount = 0

        var currentTable: String? = null

        sqlFile.bufferedReader(StandardCharsets.UTF_8).useLines { lines ->
            for (rawLine in lines) {
                val line = rawLine.trimEnd('\r')
                if (currentTable == null) {
                    if (line.startsWith("COPY userdb.")) {
                        val tableName = line.removePrefix("COPY userdb.").substringBefore(' ').trim()
                        currentTable = tableName
                    }
                    continue
                }
                if (line == "\\.") {
                    currentTable = null
                    continue
                }

                val cols = splitCopyRow(line)
                when (currentTable) {
                    "teoria" -> {
                        if (cols.size >= 2) {
                            val id = cols[0].toIntOrNull() ?: continue
                            theories[id] = cols[1]
                        }
                    }
                    "incluye" -> {
                        if (cols.size >= 2) {
                            val parentId = cols[0].toIntOrNull() ?: continue
                            val childId = cols[1].toIntOrNull() ?: continue
                            includes.add(parentId to childId)
                        }
                    }
                    "simbolo" -> {
                        // id, notacion_latex, argumentos, esinfijo, asociatividad, precedencia, notacion, teoriaid, tipo
                        if (cols.size >= 9) {
                            val id = cols[0].toIntOrNull() ?: continue
                            val def = SymbolDef(
                                id = id,
                                latexNotation = cols[1],
                                arguments = cols[2].toIntOrNull() ?: 0,
                                isInfix = cols[3] == "t",
                                associativity = cols[4].toIntOrNull() ?: 0,
                                precedence = cols[5].toIntOrNull() ?: 0,
                                notationTemplate = cols[6],
                                theoryId = cols[7].toIntOrNull() ?: 1,
                                type = cols[8]
                            )
                            ctx.registerSymbol(def)
                            symbolsCount++
                        }
                    }
                    "purecombstheorems" -> {
                        if (cols.size >= 2) {
                            val id = cols[0].toIntOrNull() ?: continue
                            pureCombs[id] = cols[1]
                        }
                    }
                    "teorema" -> {
                        // id, enunciado, esquema, aliases, purecombstheoid, constlist
                        if (cols.size >= 6) {
                            val id = cols[0].toIntOrNull() ?: continue
                            val consts = cols[5].split(',').mapNotNull { it.trim().toIntOrNull() }
                            teoremas[id] = TeoremaRow(
                                id = id,
                                enunciado = cols[1],
                                esquema = cols[2] == "t",
                                pureCombsTheoId = cols[4].toIntOrNull(),
                                constList = consts
                            )
                        }
                    }
                    "resuelve" -> {
                        // id, nombreteorema, numeroteorema, resuelto, loginusuario, teoremaid, categoriaid, variables, teoriaid
                        if (cols.size >= 9) {
                            val id = cols[0].toIntOrNull() ?: continue
                            resuelves[id] = ResuelveRow(
                                id = id,
                                nombreTeorema = cols[1],
                                numeroTeorema = cols[2],
                                resuelto = cols[3] == "t",
                                loginUsuario = cols[4],
                                teoremaId = cols[5].toIntOrNull() ?: continue,
                                variables = cols[7],
                                teoriaId = cols[8].toIntOrNull() ?: 1
                            )
                        }
                    }
                    "solucion" -> {
                        // id, resuelveid, resuelto, demostracion, metodo
                        if (cols.size >= 5) {
                            val id = cols[0].toIntOrNull() ?: continue
                            val resId = cols[1].toIntOrNull() ?: continue
                            soluciones.add(
                                SolucionRow(
                                    id = id,
                                    resuelveId = resId,
                                    resuelto = cols[2] == "t",
                                    demostracion = cols[3],
                                    metodo = cols[4]
                                )
                            )
                        }
                    }
                }
            }
        }

        // Populate theory hierarchy DAG
        for ((parentId, childId) in includes) {
            runCatching { ctx.hierarchy.addInclusion(parentId, childId) }
        }

        // Register all theorems in the in-memory context
        for (res in resuelves.values) {
            val theo = teoremas[res.teoremaId] ?: continue
            ctx.registerTheorem(
                TheoremRef(
                    number = res.numeroTeorema,
                    combinatorStatement = theo.enunciado,
                    name = res.nombreTeorema,
                    variables = res.variables,
                    theoryId = res.teoriaId,
                    isAxiom = theo.esquema,
                    isProved = res.resuelto,
                    pureCombinator = theo.pureCombsTheoId?.let { pureCombs[it] },
                    constList = theo.constList
                )
            )
        }

        // Collect all solved proofs with non-empty derivation terms
        val solvedProofs = soluciones
            .filter { it.resuelto && it.demostracion.isNotBlank() }
            .mapNotNull { sol ->
                val res = resuelves[sol.resuelveId] ?: return@mapNotNull null
                val theo = teoremas[res.teoremaId] ?: return@mapNotNull null
                DumpSolution(
                    solutionId = sol.id,
                    resuelveId = sol.resuelveId,
                    theoremId = theo.id,
                    theoremNumber = res.numeroTeorema,
                    theoremName = res.nombreTeorema,
                    userLogin = res.loginUsuario,
                    theoryId = res.teoriaId,
                    expectedCombinator = theo.enunciado,
                    proofString = sol.demostracion,
                    methodString = sol.metodo
                )
            }

        return LoadedDump(
            context = ctx,
            theories = theories,
            symbolsCount = symbolsCount,
            theoremsCount = teoremas.size,
            solvedProofs = solvedProofs
        )
    }

    /**
     * Splits a PostgreSQL `COPY ... FROM stdin` tab-delimited row and unescapes `\t`, `\n`, `\r`, `\\`, `\N`.
     */
    private fun splitCopyRow(line: String): List<String> {
        val rawCols = line.split('\t')
        return rawCols.map { raw ->
            if (raw == "\\N") "" else unescapeCopyField(raw)
        }
    }

    private fun unescapeCopyField(s: String): String {
        if (!s.contains('\\')) return s
        val sb = StringBuilder(s.length)
        var i = 0
        while (i < s.length) {
            val c = s[i]
            if (c == '\\' && i + 1 < s.length) {
                when (val next = s[i + 1]) {
                    '\\' -> { sb.append('\\'); i += 2 }
                    't' -> { sb.append('\t'); i += 2 }
                    'n' -> { sb.append('\n'); i += 2 }
                    'r' -> { sb.append('\r'); i += 2 }
                    else -> { sb.append('\\').append(next); i += 2 }
                }
            } else {
                sb.append(c)
                i++
            }
        }
        return sb.toString()
    }
}
