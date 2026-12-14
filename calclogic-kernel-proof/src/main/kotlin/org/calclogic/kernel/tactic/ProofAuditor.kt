package org.calclogic.kernel.tactic

import org.calclogic.kernel.lambdacalculo.App
import org.calclogic.kernel.lambdacalculo.Bracket
import org.calclogic.kernel.lambdacalculo.Term
import org.calclogic.kernel.lambdacalculo.TypedA
import org.calclogic.kernel.lambdacalculo.TypedD
import org.calclogic.kernel.lambdacalculo.TypedH
import org.calclogic.kernel.lambdacalculo.TypedI
import org.calclogic.kernel.lambdacalculo.TypedL
import org.calclogic.kernel.lambdacalculo.TypedM
import org.calclogic.kernel.lambdacalculo.TypedS
import org.calclogic.kernel.spi.KernelContextHolder
import org.calclogic.kernel.spi.TheoryContext

/**
 * Complete audit report for a CalcLogic proof derivation (analogous to Lean 4's `#print axioms`).
 */
data class ProofAuditReport(
    val provenStatement: String?,
    val isSoundAndClosed: Boolean,
    val containsSorry: Boolean,
    val undischargedHypotheses: List<String>,
    val axiomsUsed: Set<String>,
    val usedDeduction: Boolean,
    val usedSymmetry: Boolean,
    val usedLeibniz: Boolean,
    val usedInstantiation: Boolean,
    val nodeCount: Int,
    val maxDepth: Int
) {
    fun toHumanSummary(): String = buildString {
        appendLine("Proof Audit Report:")
        appendLine("  Sound & Closed : $isSoundAndClosed")
        appendLine("  Statement      : ${provenStatement ?: "<INVALID / UNTYPED>"}")
        appendLine("  Contains sorry : $containsSorry")
        appendLine("  Open hyps      : ${if (undischargedHypotheses.isEmpty()) "none" else undischargedHypotheses.joinToString(", ")}")
        appendLine("  Axioms used    : ${if (axiomsUsed.isEmpty()) "none" else axiomsUsed.sorted().joinToString(", ")}")
        appendLine("  Rules used     : DE=$usedDeduction, S=$usedSymmetry, L=$usedLeibniz, I=$usedInstantiation")
        append("  Size           : $nodeCount nodes, max depth $maxDepth")
    }
}

/**
 * Independent proof certificate auditor.
 *
 * Re-verifies a derivation [Term] against the TCB, checks for any leaked [TypedH] hypotheses
 * or `SORRY` holes, collects all referenced axioms/theorems, and computes derivation metrics.
 */
object ProofAuditor {

    fun audit(proof: Term, ctx: TheoryContext): ProofAuditReport = KernelContextHolder.withContext(ctx) {
        val provenType = try {
            proof.type()
        } catch (_: Exception) {
            null
        }

        val axioms = linkedSetOf<String>()
        val openHyps = mutableListOf<String>()
        var hasSorry = false
        var usedD = false
        var usedS = false
        var usedL = false
        var usedI = false
        var nodes = 0
        var maxDepth = 0

        fun walk(t: Term, depth: Int) {
            nodes++
            if (depth > maxDepth) maxDepth = depth
            when (t) {
                is TypedH -> {
                    val label = t.nSt?.takeIf { it.isNotBlank() } ?: "H?"
                    if (label == Tactics.SORRY_LABEL) {
                        hasSorry = true
                    } else {
                        openHyps.add("$label: ${t.type()}")
                    }
                }
                is TypedD -> {
                    usedD = true
                    // Walk the translated pure equational derivation so discharged hypotheses are NOT counted as open
                    val translated = t.proof
                    if (translated != null) {
                        walk(translated, depth + 1)
                    } else {
                        walk(t.subProof, depth + 1)
                    }
                }
                is TypedM -> {
                    val label = t.nSt?.takeIf { it.isNotBlank() } ?: t.combDBType ?: t.type()?.toString() ?: "M"
                    axioms.add(label)
                }
                is TypedA -> {
                    val label = t.nSt?.takeIf { it.isNotBlank() } ?: t.combDBType ?: t.type()?.toString() ?: "A"
                    axioms.add(label)
                }
                is TypedS -> usedS = true
                is TypedL -> usedL = true
                is TypedI -> usedI = true
                is App -> {
                    walk(t.p, depth + 1)
                    walk(t.q, depth + 1)
                }
                is Bracket -> walk(t.t, depth + 1)
            }
        }

        walk(proof, 1)

        ProofAuditReport(
            provenStatement = provenType?.toString(),
            isSoundAndClosed = provenType != null && !hasSorry && openHyps.isEmpty(),
            containsSorry = hasSorry,
            undischargedHypotheses = openHyps,
            axiomsUsed = axioms,
            usedDeduction = usedD,
            usedSymmetry = usedS,
            usedLeibniz = usedL,
            usedInstantiation = usedI,
            nodeCount = nodes,
            maxDepth = maxDepth
        )
    }
}
