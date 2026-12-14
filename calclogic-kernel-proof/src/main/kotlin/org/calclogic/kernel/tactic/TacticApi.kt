package org.calclogic.kernel.tactic

import org.calclogic.kernel.spi.TheoryContext

/**
 * Self-contained proof certificate / artifact separating kernel-verified derivation (`derivation`)
 * from optional UI/presentation metadata (`methodTree`, `variableNames`).
 *
 * Note: `statement` and `derivation` will be typed to `Term` once `lambdacalculo` is migrated in Step 2;
 * using `Any` as a placeholder avoids premature coupling before Step 2 lands.
 */
data class ProofArtifact @JvmOverloads constructor(
    val statementCombinator: String,
    val derivationCombinator: String,
    val methodTree: String? = null,
    val variableNames: String = ""
)

/**
 * A proof goal in an LCF-style proof session: target statement plus active local hypotheses.
 */
data class Goal @JvmOverloads constructor(
    val targetStatement: String,
    val localHypotheses: List<String> = emptyList(),
    val theoryId: Int = 1
)

/**
 * Result of applying an LCF [Tactic] to a [Goal].
 *
 * Follows the de Bruijn criterion: a successful tactic produces zero or more subgoals
 * together with a validation function (`validate`) that assembles a kernel-verified
 * proof term once all subgoals are discharged.
 */
sealed class TacticResult<T> {
    data class Success<T>(
        val subgoals: List<Goal>,
        val validate: (List<T>) -> T
    ) : TacticResult<T>()

    data class Failure<T>(
        val reason: String,
        val details: String? = null
    ) : TacticResult<T>()
}

/**
 * LCF-style tactic interface: `(Goal, TheoryContext) -> TacticResult<T>`.
 */
fun interface Tactic<T> {
    fun apply(goal: Goal, context: TheoryContext): TacticResult<T>
}
