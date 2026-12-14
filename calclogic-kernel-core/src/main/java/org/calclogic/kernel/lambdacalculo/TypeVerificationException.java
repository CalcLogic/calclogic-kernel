package org.calclogic.kernel.lambdacalculo;

import org.calclogic.kernel.diagnostics.KernelError;

/**
 * Checked exception thrown by the CalcLogic TCB whenever a derivation step,
 * type check, instantiation, or deduction transformation violates soundness.
 *
 * Carries an optional structured {@link KernelError} for both UI diagnostics
 * and automated LLM proof-repair loops while remaining 100% backward compatible.
 *
 * @author federico
 */
public class TypeVerificationException extends Exception {

    private final KernelError kernelError;

    public TypeVerificationException() {
        super();
        this.kernelError = null;
    }

    public TypeVerificationException(String msg) {
        super(msg);
        this.kernelError = null;
    }

    public TypeVerificationException(KernelError error) {
        super(error != null ? ("[" + error.getCode() + "] " + error.getMessage()) : null);
        this.kernelError = error;
    }

    public KernelError getKernelError() {
        return kernelError;
    }

    public String getErrorCode() {
        return kernelError != null ? kernelError.getCode() : "E_TYPE_VERIFICATION";
    }
}
