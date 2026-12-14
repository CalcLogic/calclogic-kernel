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

    /**
     * Moves open subgoal at [index] to the front (index 0) so the user can work on subgoals
     * in any order (like Lean's `swap` / `pick_goal`), preserving exact proof assembly order.
     */
    fun focusGoal(index: Int): Boolean {
        val current = history.last()
        if (index <= 0 || index >= current.openGoals.size) return false
        val reordered = listOf(current.openGoals[index]) +
            current.openGoals.subList(0, index) +
            current.openGoals.subList(index + 1, current.openGoals.size)
        val prevValidator = current.validator
        val reorderedValidator: (List<Term>) -> Term = { proofs ->
            val picked = proofs.first()
            val rest = proofs.drop(1)
            val originalOrder = rest.subList(0, index) + listOf(picked) + rest.subList(index, rest.size)
            prevValidator(originalOrder)
        }
        history.addLast(Frame(reordered, reorderedValidator, current.usedSorry))
        lastError = null
        return true
    }

    /**
     * Assembles the final kernel-verified [Term] once [isComplete] is true,
     * independently checking that the assembled proof's type matches [rootGoal]
     * (preserving free-variable identities) and contains no undischarged hypotheses unless [containsSorry] is true.
     */
    fun buildProof(): Term {
        check(isComplete) { "Cannot build proof while ${openGoals.size} goal(s) remain open" }
        val proof = history.last().validator(emptyList())
        org.calclogic.kernel.spi.KernelContextHolder.withContext(context) {
            val provenType = proof.type()
                ?: throw IllegalStateException("Assembled proof term has no valid TCB type")
            val rawRoot = org.calclogic.kernel.parse.CombUtilities.getTerm(rootGoal.targetStatement, "lcf", context.symbols)
            if (rawRoot != null) {
                val expectedType = if (rawRoot.nPhi() > 0) {
                    org.calclogic.kernel.lambdacalculo.TypedA(rawRoot, "lcf").type()
                } else {
                    rawRoot
                }
                check(Tactics.sameEqualityIgnoringOuterLambdaOrder(provenType, expectedType)) {
                    "Assembled proof type mismatch: expected $expectedType, got $provenType"
                }
            }
            if (!containsSorry) {
                check(!proof.containsAnyHypothesis()) {
                    "Assembled proof still contains undischarged local hypotheses"
                }
            }
        }
        return proof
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
