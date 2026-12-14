package org.calclogic.kernel.spi

/**
 * Self-contained catalog of foundational Gries (Ch. 3) propositional axioms/theorems used
 * internally by kernel transformations (`TypedM`, `DeductionTransformer`, and proof-method
 * closing steps).
 *
 * The kernel ALWAYS resolves these internal structural axioms from this immutable in-memory
 * catalog rather than querying any external database, keeping the TCB 100% self-contained.
 */
object CorePropositionalLibrary {
    /** 3.1: Associativity of equivalence: [((p == q) == r) = (p == (q == r))] */
    const val AX_ASSOC_EQV: String =
        "= (\\Phi_{bb} (\\Phi_{bbb} \\Phi_{b} c_{1}) c_{1}) (\\Phi_{cbbb} c_{1} \\Phi_{bb} \\Phi_{bb} c_{1})"

    /** 3.2: Symmetry of equivalence: [(p == q) = (q == p)] */
    const val AX_SYMM_EQV: String =
        "= (\\Phi_{bb} \\Phi_{b} c_{1}) (\\Phi_{cb} c_{1} \\Phi_{cb})"

    /** 3.3.a: Identity of equivalence: [(true == q) = q] */
    const val AX_ID_EQV: String =
        "= \\Phi_{} (\\Phi_{cb} c_{8} c_{1})"

    /** 3.3.b: Reflexivity of equivalence: [(q == q) = true] */
    const val AX_REFL_EQV: String =
        "= (\\Phi_{(b,)} c_{1}) (\\Phi_{K} c_{8})"

    /** [true = T] */
    const val AX_TRUE: String = "= T c_{8}"

    /** 3.76.g: Reflexivity of implication: [p => p = T] */
    const val AX_REFL_IMP: String =
        "= (\\Phi_{K} T) (\\Phi_{(b,)} c_{2})"

    /** 3.72: Right zero of implication: [p => true = true] */
    const val AX_RIGHT_ZERO_IMP: String =
        "= (\\Phi_{K} c_{8}) (\\Phi_{b} (c_{2} c_{8}))"

    /** 3.73: Left identity of implication: [true => p = p] */
    const val AX_LEFT_ID_IMP: String =
        "= \\Phi_{} (\\Phi_{cb} c_{8} c_{2})"

    /** 3.85.a: Replace by true: [p => E.p = p => E.true] */
    const val AX_REPLACE_BY_TRUE: String =
        "= (\\Phi_{bbc} \\Phi_{b} c_{2} c_{8}) (\\Phi_{b} (\\Phi_{(bb,)} c_{2}))"

    /** 3.64: Self-distributivity of implication: [p => (q => r) = (p => q) => (p => r)] */
    const val AX_DIST_IMP: String =
        "= (\\Phi_{bb} (\\Phi_{c(bbb,)} c_{2} \\Phi_{bcb} c_{2}) c_{2}) (\\Phi_{ccbb} \\Phi_{cbb} c_{2} \\Phi_{ccb} c_{2})"

    const val AX_LEIBNIZ_EQ15 = "= (\\Phi_{K} (\\Phi_{K} (\\Phi_{K} T))) (\\Phi_{c(ccb,)} c_{15} c_{1} (\\Phi_{(bbb,b)} c_{2}) \\Phi_{(cbbb,b)})"

    @JvmStatic
    fun allCoreTheorems(): List<TheoremRef> = listOf(
        TheoremRef("3.1", AX_ASSOC_EQV, "Associativity of equivalence", ";r,q,p", isAxiom = true),
        TheoremRef("3.2", AX_SYMM_EQV, "Symmetry of equivalence", ";p,q", isAxiom = true),
        TheoremRef("3.3.a", AX_ID_EQV, "Identity of equivalence", ";q", isAxiom = true),
        TheoremRef("3.3.b", AX_REFL_EQV, "Reflexivity of equivalence", ";q", isAxiom = true),
        TheoremRef("true", AX_TRUE, "True", "", isAxiom = true),
        TheoremRef("3.76.g", AX_REFL_IMP, "Reflexivity of implication", ";p", isAxiom = true),
        TheoremRef("3.72", AX_RIGHT_ZERO_IMP, "Right zero of implication", ";p", isAxiom = true),
        TheoremRef("3.73", AX_LEFT_ID_IMP, "Left identity of implication", ";p", isAxiom = true),
        TheoremRef("3.84.a", AX_LEIBNIZ_EQ15, "Leibniz substitution for =", ";E,f,e", isAxiom = true),
        TheoremRef("3.85.a", AX_REPLACE_BY_TRUE, "Replace by true", ";E,p", isAxiom = true),
        TheoremRef("3.64", AX_DIST_IMP, "Distributivity of implication", ";r,p,q", isAxiom = true)
    )
}
