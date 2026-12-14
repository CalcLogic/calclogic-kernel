package org.calclogic.kernel.tactic

import org.calclogic.kernel.lambdacalculo.App
import org.calclogic.kernel.lambdacalculo.Bracket
import org.calclogic.kernel.lambdacalculo.TcbTypeChecker
import org.calclogic.kernel.lambdacalculo.Term
import org.calclogic.kernel.lambdacalculo.TypedA
import org.calclogic.kernel.lambdacalculo.TypedD
import org.calclogic.kernel.lambdacalculo.TypedH
import org.calclogic.kernel.lambdacalculo.TypedI
import org.calclogic.kernel.lambdacalculo.TypedL
import org.calclogic.kernel.lambdacalculo.TypedM
import org.calclogic.kernel.lambdacalculo.TypedMApp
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
    val unregisteredAxioms: Set<String>,
    val usedDeduction: Boolean,
    val usedSymmetry: Boolean,
    val usedLeibniz: Boolean,
    val usedInstantiation: Boolean,
    val nodeCount: Int,
    val maxDepth: Int,
    val typeError: String? = null
) {
    /** True when the proof is closed, sorry-free, well-typed, and every leaf axiom is registered in [TheoryContext.theorems]. */
    val isStrictlyCertified: Boolean get() = isSoundAndClosed && unregisteredAxioms.isEmpty()

    fun toHumanSummary(): String = buildString {
        appendLine("Proof Audit Report:")
        appendLine("  Sound & Closed : $isSoundAndClosed (strictly certified: $isStrictlyCertified)")
        appendLine("  Statement      : ${provenStatement ?: "<INVALID / UNTYPED>"}")
        if (typeError != null) {
            appendLine("  Type Error     : $typeError")
        }
        appendLine("  Contains sorry : $containsSorry")
        appendLine("  Open hyps      : ${if (undischargedHypotheses.isEmpty()) "none" else undischargedHypotheses.joinToString(", ")}")
        appendLine("  Axioms used    : ${if (axiomsUsed.isEmpty()) "none" else axiomsUsed.sorted().joinToString(", ")}")
        if (unregisteredAxioms.isNotEmpty()) {
            appendLine("  Unregistered   : ${unregisteredAxioms.sorted().joinToString(", ")}")
        }
        appendLine("  Rules used     : DE=$usedDeduction, S=$usedSymmetry, L=$usedLeibniz, I=$usedInstantiation")
        append("  Size           : $nodeCount nodes, max depth $maxDepth")
    }
}

/**
 * Independent proof certificate auditor.
 *
 * Walks the entire derivation AST — including inner subtrees of [TypedM], [TypedMApp], and [TypedD] —
 * to detect any leaked [TypedH] hypotheses or `SORRY` holes, distinguish registered theorems/axioms
 * from unregistered [TypedA] assumptions, and compute derivation metrics.
 */
object ProofAuditor {

    fun audit(proof: Term, ctx: TheoryContext): ProofAuditReport = KernelContextHolder.withContext(ctx) {
        val provenType = try {
            proof.type()
        } catch (_: Exception) {
            null
        }

        val axioms = linkedSetOf<String>()
        val unregistered = linkedSetOf<String>()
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
                    // CRITICAL: TypedM wraps an inner derivation `proof_` which may contain TypedH/SORRY or axioms!
                    val inner = t.proof
                    if (inner != null && inner !== t) {
                        walk(inner, depth + 1)
                    } else {
                        val label = t.nSt?.takeIf { it.isNotBlank() } ?: t.combDBType ?: t.type()?.toString() ?: "M"
                        axioms.add(label)
                    }
                }
                is TypedMApp -> {
                    val inner = t.proof
                    if (inner != null && inner !== t) {
                        walk(inner, depth + 1)
                    }
                    walk(t.p, depth + 1)
                    walk(t.q, depth + 1)
                }
                is TypedA -> {
                    val nSt = t.nSt?.takeIf { it.isNotBlank() }
                    val comb = t.combDBType?.takeIf { it.isNotBlank() } ?: t.type()?.traducBD()?.toString()
                    val label = nSt ?: comb ?: t.type()?.toString() ?: "A"
                    axioms.add(label)
                    val isKnown = (nSt != null && ctx.theorems.findByNumber(nSt, null) != null) ||
                        (comb != null && ctx.theorems.findByCombinator(comb, null) != null)
                    if (!isKnown) {
                        unregistered.add(label)
                    }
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

        // Also cross-check TCB's own containsAnyHypothesis() as a defense-in-depth invariant
        val tcbHasHyp = try {
            proof.containsAnyHypothesis()
        } catch (_: Exception) {
            true
        }
        if (tcbHasHyp && !hasSorry && openHyps.isEmpty()) {
            openHyps.add("H_TCB_DETECTED")
        }

        val typeErr = try {
            TcbTypeChecker.checkProofTreeWellTyped(proof, ctx.symbols)
            null
        } catch (e: Exception) {
            e.message ?: e.javaClass.simpleName
        }

        ProofAuditReport(
            provenStatement = provenType?.toString(),
            isSoundAndClosed = provenType != null && !hasSorry && openHyps.isEmpty() && !tcbHasHyp && typeErr == null,
            containsSorry = hasSorry,
            undischargedHypotheses = openHyps,
            axiomsUsed = axioms,
            unregisteredAxioms = unregistered,
            usedDeduction = usedD,
            usedSymmetry = usedS,
            usedLeibniz = usedL,
            usedInstantiation = usedI,
            nodeCount = nodes,
            maxDepth = maxDepth,
            typeError = typeErr
        )
    }
}
