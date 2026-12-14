package org.calclogic.kernel.tactic

import org.calclogic.kernel.lambdacalculo.App
import org.calclogic.kernel.lambdacalculo.Term
import org.calclogic.kernel.parse.CombUtilities
import org.calclogic.kernel.spi.KernelContextHolder
import org.calclogic.kernel.spi.TheoryContext

enum class SearchSuggestionKind {
    EXACT,
    REWRITE_FORWARD,
    REWRITE_REVERSE
}

data class SearchSuggestion(
    val kind: SearchSuggestionKind,
    val theoremNumber: String,
    val theoremName: String,
    val description: String,
    val closesGoal: Boolean,
    val resultingGoal: String?,
    val tactic: Tactic<Term>
)

/**
 * Automated premise selection and library search engine (CalcLogic's counterpart to Lean 4's `exact?` and `rw?`).
 *
 * Scans proved theorems in the active [TheoryContext] and returns kernel-validated [SearchSuggestion]s
 * ranked by whether they close the goal immediately, or rewrite the goal forward/backward.
 */
object LibrarySearchEngine {

    /**
     * `exact?`: searches for theorems that close [goal] directly (exact match).
     */
    fun exactSearch(
        goal: Goal,
        ctx: TheoryContext,
        user: String = "search",
        limit: Int = 10
    ): List<SearchSuggestion> = KernelContextHolder.withContext(ctx) {
        val results = mutableListOf<SearchSuggestion>()
        val proved = ctx.theorems.findAllProved(goal.theoryId)
        for (ref in proved) {
            if (results.size >= limit) break
            val tactic = Tactics.byTheorem(ref.number, user)
            val outcome = tactic.apply(goal, ctx)
            if (outcome is TacticResult.Success && outcome.subgoals.isEmpty()) {
                results.add(
                    SearchSuggestion(
                        kind = SearchSuggestionKind.EXACT,
                        theoremNumber = ref.number,
                        theoremName = ref.name,
                        description = "byTheorem(\"${ref.number}\")",
                        closesGoal = true,
                        resultingGoal = null,
                        tactic = tactic
                    )
                )
            }
        }
        results
    }

    /**
     * `rw?`: searches for equality theorems that can rewrite [goal] forward or backward.
     * Suggestions that immediately close the goal (reducing LHS to RHS) are ranked first.
     */
    fun rwSearch(
        goal: Goal,
        ctx: TheoryContext,
        user: String = "search",
        limit: Int = 20
    ): List<SearchSuggestion> = KernelContextHolder.withContext(ctx) {
        val results = mutableListOf<SearchSuggestion>()
        val proved = ctx.theorems.findAllProved(goal.theoryId)
        for (ref in proved) {
            if (results.size >= limit) break
            val axTerm = CombUtilities.getTerm("A^{${ref.combinatorStatement}}", user, ctx.symbols) ?: continue
            val axType = axTerm.type() ?: continue
            if (axType !is App || (axType.p as? App)?.q?.containT() == true) continue

            for (reverse in listOf(false, true)) {
                if (results.size >= limit) break
                val rwTactic = RewriteEngine.rw(axTerm, reverse = reverse, user = user)
                val outcome = rwTactic.apply(goal, ctx)
                if (outcome is TacticResult.Success) {
                    val closes = outcome.subgoals.isEmpty()
                    val dirLabel = if (reverse) "<- ${ref.number}" else ref.number
                    results.add(
                        SearchSuggestion(
                            kind = if (reverse) SearchSuggestionKind.REWRITE_REVERSE else SearchSuggestionKind.REWRITE_FORWARD,
                            theoremNumber = ref.number,
                            theoremName = ref.name,
                            description = "rw [$dirLabel]",
                            closesGoal = closes,
                            resultingGoal = outcome.subgoals.firstOrNull()?.targetStatement,
                            tactic = rwTactic
                        )
                    )
                }
            }
        }
        results.sortedByDescending { it.closesGoal }
    }

    /**
     * Combined `exact?` + `rw?` search, prioritizing suggestions that close [goal] in one step.
     */
    fun search(
        goal: Goal,
        ctx: TheoryContext,
        user: String = "search",
        limit: Int = 15
    ): List<SearchSuggestion> {
        val exact = exactSearch(goal, ctx, user, limit)
        if (exact.size >= limit) return exact.take(limit)
        val rw = rwSearch(goal, ctx, user, limit - exact.size)
        return (exact + rw).sortedByDescending { it.closesGoal }.take(limit)
    }
}
