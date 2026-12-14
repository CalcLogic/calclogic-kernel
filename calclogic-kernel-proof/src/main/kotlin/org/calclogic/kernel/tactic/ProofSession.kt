package org.calclogic.kernel.tactic

import org.calclogic.kernel.lambdacalculo.Term
import org.calclogic.kernel.spi.TheoryContext

/**
 * Immutable snapshot of an interactive [ProofSession], suitable for JSON serialization
 * in a REST API, LSP infoview, or LLM proof-repair loop.
 */
data class SessionSnapshot(
    val rootGoal: String,
    val openGoals: List<Goal>,
    val isComplete: Boolean,
    val containsSorry: Boolean,
    val stepCount: Int,
    val lastError: String? = null
)

/**
 * Stateful LCF interactive proof session with `apply`, `undo`, and kernel-certified extraction.
 *
 * Maintains a stack of validation closures so that once all open goals are discharged,
 * calling [buildProof] assembles and verifies the complete [Term] through the TCB.
 */
class ProofSession(
    val rootGoal: Goal,
    private val context: TheoryContext
) {
    private data class Frame(
        val openGoals: List<Goal>,
        val validator: (List<Term>) -> Term,
        val usedSorry: Boolean
    )

    private val history = ArrayDeque<Frame>()
    private var lastError: String? = null

    init {
        history.addLast(Frame(listOf(rootGoal), { it.single() }, usedSorry = false))
    }

    val openGoals: List<Goal> get() = history.last().openGoals
    val isComplete: Boolean get() = openGoals.isEmpty()
    val containsSorry: Boolean get() = history.last().usedSorry
    val stepCount: Int get() = history.size - 1

    /**
     * Applies [tactic] to the first open goal. Returns `true` on success, `false` on failure
     * (recording the diagnostic in [snapshot]).
     */
    fun apply(tactic: Tactic<Term>, isSorryTactic: Boolean = false): Boolean {
        val current = history.last()
        if (current.openGoals.isEmpty()) {
            lastError = "No open goals remaining"
            return false
        }
        val focus = current.openGoals.first()
        val remaining = current.openGoals.drop(1)

        return when (val result = tactic.apply(focus, context)) {
            is TacticResult.Failure -> {
                lastError = if (result.details != null) "${result.reason} (${result.details})" else result.reason
                false
            }
            is TacticResult.Success -> {
                lastError = null
                val newOpenGoals = result.subgoals + remaining
                val newCount = result.subgoals.size
                val prevValidator = current.validator
                val composedValidator: (List<Term>) -> Term = { allProofs ->
                    val focusProof = result.validate(allProofs.subList(0, newCount))
                    val restProofs = allProofs.subList(newCount, allProofs.size)
                    prevValidator(listOf(focusProof) + restProofs)
                }
                history.addLast(
                    Frame(
                        openGoals = newOpenGoals,
                        validator = composedValidator,
                        usedSorry = current.usedSorry || isSorryTactic
                    )
                )
                true
            }
        }
    }

    /** Undoes the last tactic step. Returns `false` if already at the initial state. */
    fun undo(): Boolean {
        if (history.size <= 1) return false
        history.removeLast()
        lastError = null
        return true
    }

    /** Assembles the final kernel-verified [Term] once [isComplete] is true. */
    fun buildProof(): Term {
        check(isComplete) { "Cannot build proof while ${openGoals.size} goal(s) remain open" }
        return history.last().validator(emptyList())
    }

    fun toArtifact(): ProofArtifact {
        val proof = buildProof()
        return ProofArtifact(
            statementCombinator = rootGoal.targetStatement,
            derivationCombinator = proof.toString(),
            methodTree = if (containsSorry) "LCF(sorry)" else "LCF"
        )
    }

    fun snapshot(): SessionSnapshot = SessionSnapshot(
        rootGoal = rootGoal.targetStatement,
        openGoals = openGoals,
        isComplete = isComplete,
        containsSorry = containsSorry,
        stepCount = stepCount,
        lastError = lastError
    )
}
