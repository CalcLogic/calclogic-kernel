package org.calclogic.kernel.proof

/**
 * Pure feedback/error container replacing legacy `com.calclogic.forms.GenericResponse`
 * inside `CrudOperations.findStatement(...)`.
 */
class ProofFeedback {
    var error: String? = null
}
