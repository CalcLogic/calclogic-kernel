package org.calclogic.kernel.proof

/**
 * Pure feedback/error container replacing legacy `com.calclogic.forms.GenericResponse`
 * inside `CrudOperations.findStatement(...)`.
 */
open class ProofFeedback {
    open var error: String? = null
}
