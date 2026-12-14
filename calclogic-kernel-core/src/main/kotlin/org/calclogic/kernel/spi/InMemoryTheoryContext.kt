package org.calclogic.kernel.spi

import org.calclogic.kernel.theory.TheoryHierarchy
import java.util.LinkedHashMap

/**
 * Zero-database, thread-safe-friendly in-memory implementation of [TheoryContext] for unit tests,
 * the standalone CLI verifier, and future LLM/DSL benchmarks.
 *
 * Pre-loads [CoreLogicSymbols] and [CorePropositionalLibrary] by default and enforces theory
 * visibility using [TheoryHierarchy].
 */
class InMemoryTheoryContext @JvmOverloads constructor(
    includeCoreDefaults: Boolean = true
) : TheoryContext {

    private val symbolMap = LinkedHashMap<Int, SymbolDef>()
    private val symAssocIdOps = mutableSetOf<Int>()
    private val identityOfOp = mutableMapOf<Int, MutableSet<Int>>()
    private val transitiveOps = mutableSetOf<Int>()
    private val symmetricOpMap = mutableMapOf<Int, Int>()

    private val theoremList = mutableListOf<TheoremRef>()
    private val byCombinator = LinkedHashMap<String, MutableList<TheoremRef>>()
    private val byNumber = LinkedHashMap<String, MutableList<TheoremRef>>()
    private val byPureCombinator = LinkedHashMap<String, MutableList<TheoremRef>>()

    private val abbreviationMap = LinkedHashMap<String, AbbreviationDef>()

    override val hierarchy: TheoryHierarchy = TheoryHierarchy()

    override val symbols: SymbolRegistry = object : SymbolRegistry {
        override fun getSymbol(id: Int): SymbolDef? = symbolMap[id]

        override fun getAllSymbols(): List<SymbolDef> = symbolMap.values.toList()

        override fun getSymbolsByTheory(theoryId: Int): List<SymbolDef> {
            val visible = hierarchy.visibleTheoryIds(theoryId)
            return symbolMap.values.filter { it.theoryId in visible }
        }

        override fun isSymmetAssociaBinaOpWithIdentity(id: Int): Boolean =
            id == 4 || id == 5 || id in symAssocIdOps

        override fun isIdentityOfOp(identityId: Int, opId: Int): Boolean {
            if (opId == 4) return identityId == 9
            if (opId == 5) return identityId == 8
            return identityOfOp[opId]?.contains(identityId) == true
        }

        override fun getAllTransitiveOps(): List<SymbolDef> =
            transitiveOps.mapNotNull { symbolMap[it] }

        override fun isTransitiveOp(opId: Int): String {
            val transTheorems = byPureCombinator[PURE_TRANSITIVITY] ?: emptyList()
            for (t in transTheorems) {
                if (t.constList.size == 1 && t.constList[0] == opId) {
                    return "ec_{$opId}"
                }
            }
            val symTheorems = byPureCombinator[PURE_SYMMETRY_DUAL] ?: emptyList()
            for (t in symTheorems) {
                if (t.constList.size == 2) {
                    if (t.constList[1] == opId) return "ic_{${t.constList[0]}}"
                    if (t.constList[0] == opId) return "sc_{${t.constList[1]}}"
                }
            }
            return "n"
        }

        override fun isSymetric(opId: Int): String {
            val symTheorems = byPureCombinator[PURE_SYMMETRY_DUAL] ?: emptyList()
            for (t in symTheorems) {
                if (t.constList.size == 2) {
                    if (t.constList[1] == opId) return "yc_{${t.constList[0]}}"
                    if (t.constList[0] == opId) return "sc_{${t.constList[1]}}"
                }
            }
            return symmetricOpMap[opId]?.let { "sc_{$it}" } ?: "n"
        }

        override fun getSymmetricOp(opId: Int): SymbolDef? =
            symmetricOpMap[opId]?.let { symbolMap[it] }
    }

    override val theorems: TheoremRegistry = object : TheoremRegistry {
        override fun findByCombinator(combinatorStatement: String, theoryId: Int?): TheoremRef? {
            val candidates = byCombinator[combinatorStatement] ?: return null
            if (theoryId == null) return candidates.firstOrNull()
            val visible = hierarchy.visibleTheoryIds(theoryId)
            return candidates.firstOrNull { it.theoryId in visible }
        }

        override fun findByNumber(number: String, theoryId: Int?): TheoremRef? {
            val candidates = byNumber[number] ?: return null
            if (theoryId == null) return candidates.firstOrNull()
            val visible = hierarchy.visibleTheoryIds(theoryId)
            return candidates.firstOrNull { it.theoryId in visible }
        }

        override fun findAllProved(theoryId: Int?): List<TheoremRef> {
            if (theoryId == null) return theoremList.filter { it.isProved }
            val visible = hierarchy.visibleTheoryIds(theoryId)
            return theoremList.filter { it.isProved && it.theoryId in visible }
        }

        override fun findByPureCombinator(pureCombinator: String, theoryId: Int?): List<TheoremRef> {
            val candidates = byPureCombinator[pureCombinator] ?: return emptyList()
            if (theoryId == null) return candidates.filter { it.isProved }
            val visible = hierarchy.visibleTheoryIds(theoryId)
            return candidates.filter { it.isProved && it.theoryId in visible }
        }
    }

    override val abbreviations: AbbreviationRegistry = object : AbbreviationRegistry {
        override fun findByAlias(alias: String): AbbreviationDef? = abbreviationMap[alias]
        override fun findAll(): List<AbbreviationDef> = abbreviationMap.values.toList()
    }

    init {
        if (includeCoreDefaults) {
            CoreLogicSymbols.defaultDefinitions().forEach { registerSymbol(it) }
            CorePropositionalLibrary.allCoreTheorems().forEach { registerTheorem(it) }
        }
    }

    fun registerSymbol(symbol: SymbolDef): InMemoryTheoryContext {
        symbolMap[symbol.id] = symbol
        return this
    }

    fun registerMonoidOp(opId: Int, identityId: Int): InMemoryTheoryContext {
        symAssocIdOps.add(opId)
        identityOfOp.getOrPut(opId) { mutableSetOf() }.add(identityId)
        return this
    }

    fun registerTransitiveOp(opId: Int, symmetricOpId: Int? = null): InMemoryTheoryContext {
        transitiveOps.add(opId)
        if (symmetricOpId != null) {
            symmetricOpMap[opId] = symmetricOpId
        }
        return this
    }

    fun registerTheorem(theorem: TheoremRef): InMemoryTheoryContext {
        theoremList.add(theorem)
        byCombinator.getOrPut(theorem.combinatorStatement) { mutableListOf() }.add(theorem)
        if (theorem.number.isNotEmpty()) {
            byNumber.getOrPut(theorem.number) { mutableListOf() }.add(theorem)
        }
        if (!theorem.pureCombinator.isNullOrEmpty()) {
            byPureCombinator.getOrPut(theorem.pureCombinator) { mutableListOf() }.add(theorem)
        }
        return this
    }

    companion object {
        private const val PURE_TRANSITIVITY =
            "= (\\Phi_{K} (\\Phi_{K} (\\Phi_{K} (\\Phi_{K} T)))) (\\Phi_{((bb,),)} (\\Phi_{(cccbb,b)} c_{2} \\Phi_{b(bb,cb)} c_{5}) \\Phi_{c(ccbbb,)})"
        private const val PURE_SYMMETRY_DUAL =
            "= (\\Phi_{bb} \\Phi_{K} (\\Phi_{bb} \\Phi_{b})) (\\Phi_{K} (\\Phi_{cb} \\Phi_{cb} \\Phi_{cb}))"
    }

    fun registerAbbreviation(abbrev: AbbreviationDef): InMemoryTheoryContext {
        abbreviationMap[abbrev.alias] = abbrev
        return this
    }

    fun addTheoryInclusion(parentId: Int, childId: Int): InMemoryTheoryContext {
        hierarchy.addInclusion(parentId, childId)
        return this
    }
}
