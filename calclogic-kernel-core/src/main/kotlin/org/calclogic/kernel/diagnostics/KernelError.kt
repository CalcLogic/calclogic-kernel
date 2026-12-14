package org.calclogic.kernel.diagnostics

/**
 * Structured, machine- and human-readable diagnostic produced by the CalcLogic TCB.
 * Designed for both interactive UI feedback and automated LLM proof-repair loops.
 */
sealed class KernelError {
    abstract val code: String
    abstract val message: String

    data class NotAnEquality(val actual: String) : KernelError() {
        override val code: String = "E_NOT_EQUALITY"
        override val message: String =
            "Expected an equality (=) formula as inference target, but got: $actual"
    }

    data class HypothesisInstantiationForbidden(val target: String) : KernelError() {
        override val code: String = "E_HYPOTHESIS_INSTANTIATION"
        override val message: String =
            "Cannot instantiate a local hypothesis or a proof depending on an open hypothesis: $target"
    }

    data class InvalidMonoidOperator(val operatorExpr: String) : KernelError() {
        override val code: String = "E_INVALID_MONOID_OP"
        override val message: String =
            "Operator '$operatorExpr' is not a symmetric, associative binary operator with an identity element"
    }

    data class InvalidIdentityElement(val identityExpr: String, val operatorExpr: String) : KernelError() {
        override val code: String = "E_INVALID_IDENTITY"
        override val message: String =
            "'$identityExpr' is not a valid identity element for operator '$operatorExpr'"
    }

    data class SymmetryOnTruthForbidden(val formula: String) : KernelError() {
        override val code: String = "E_SYMMETRY_ON_TRUTH"
        override val message: String =
            "Symmetry (S) cannot be applied to a truth-judgment equality [P = T]: $formula"
    }

    data class NonImplicationModusPonens(val operatorId: Int, val formula: String) : KernelError() {
        override val code: String = "E_MODUS_PONENS_OP"
        override val message: String =
            "Modus Ponens requires implication (c_{2}), but found operator c_{$operatorId} in: $formula"
    }

    data class EquivalenceChainMismatch(
        val expectedLhs: String,
        val actualLhs: String,
        val leftStep: String,
        val rightStep: String
    ) : KernelError() {
        override val code: String = "E_CHAIN_MISMATCH"
        override val message: String =
            "Inference step mismatch: expected LHS '$expectedLhs' to match previous RHS, but got '$actualLhs'"
    }

    data class TransitivityIntoTruthForbidden(val rightStep: String) : KernelError() {
        override val code: String = "E_TRANSITIVITY_INTO_TRUTH"
        override val message: String =
            "Transitivity cannot chain directly into a truth-judgment [Q = T]: $rightStep"
    }

    data class InvalidInferenceApplication(
        val leftTerm: String,
        val rightTerm: String,
        val detail: String
    ) : KernelError() {
        override val code: String = "E_INVALID_APPLICATION"
        override val message: String =
            "Invalid inference application ($detail): cannot apply [$leftTerm] to [$rightTerm]"
    }

    data class NonSymmetricOperator(val operatorId: Int) : KernelError() {
        override val code: String = "E_NON_SYMMETRIC_OP"
        override val message: String =
            "Operator c_{$operatorId} has no registered symmetry/dual theorem in the active theory"
    }

    data class ArityMismatch(
        val context: String,
        val expectedArity: Int,
        val actualArity: Int,
        val expr: String
    ) : KernelError() {
        override val code: String = "E_ARITY_MISMATCH"
        override val message: String =
            "$context arity mismatch: expected $expectedArity argument(s), got $actualArity in: $expr"
    }

    data class TypeMismatch(val expectedType: String, val actualType: String) : KernelError() {
        override val code: String = "E_TYPE_MISMATCH"
        override val message: String =
            "Type mismatch: expected '$expectedType', got '$actualType'"
    }

    data class MalformedTypeSignature(val signature: String, val reason: String) : KernelError() {
        override val code: String = "E_MALFORMED_TYPE"
        override val message: String =
            "Malformed type signature '$signature': $reason"
    }

    data class UnknownSymbol(val symbolId: Int) : KernelError() {
        override val code: String = "E_UNKNOWN_SYMBOL"
        override val message: String =
            "Unknown symbol c_{$symbolId} in active SymbolRegistry"
    }

    data class UnsupportedTermTypeCheck(val termClass: String, val expr: String) : KernelError() {
        override val code: String = "E_UNSUPPORTED_TYPE_CHECK"
        override val message: String =
            "Type checking not implemented for $termClass: $expr"
    }

    data class DeductionTransformError(val reason: String) : KernelError() {
        override val code: String = "E_DEDUCTION_TRANSFORM"
        override val message: String =
            "Deduction metatheorem (DE) transformation failed: $reason"
    }

    data class VariableCapture(val variable: String, val quantifierExpr: String) : KernelError() {
        override val code: String = "E_VARIABLE_CAPTURE"
        override val message: String =
            "Quantifier variable capture detected: free variable '$variable' of hypothesis would be captured by $quantifierExpr"
    }

    data class AnalogyError(val reason: String) : KernelError() {
        override val code: String = "E_ANALOGY"
        override val message: String =
            "Proof analogy transfer failed: $reason"
    }

    data class ParseError(val reason: String) : KernelError() {
        override val code: String = "E_PARSE"
        override val message: String =
            "Combinator parse/verification error: $reason"
    }
}
