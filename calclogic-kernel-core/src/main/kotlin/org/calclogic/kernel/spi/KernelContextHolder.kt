package org.calclogic.kernel.spi

/**
 * Thread-local holder for [TheoryContext] used as a safe, per-thread bridge where
 * legacy kernel APIs (e.g., ANTLR parsers or `TypedA` constructors) do not yet accept
 * an explicit [TheoryContext] parameter.
 *
 * Replaces global mutable `static` fields (`TypedA.sm_`, `TypedA.rm_`) so concurrent
 * requests or parallel LLM workers never overwrite each other's theory context.
 */
object KernelContextHolder {
    private val defaultContext: TheoryContext = InMemoryTheoryContext()
    private val current: ThreadLocal<TheoryContext?> = ThreadLocal()

    @JvmStatic
    fun get(): TheoryContext = current.get() ?: defaultContext

    @JvmStatic
    fun set(context: TheoryContext?) {
        if (context == null) {
            current.remove()
        } else {
            current.set(context)
        }
    }

    @JvmStatic
    fun clear() {
        current.remove()
    }

    @JvmStatic
    fun <R> withContext(context: TheoryContext, block: () -> R): R {
        val previous = current.get()
        current.set(context)
        return try {
            block()
        } finally {
            if (previous == null) current.remove() else current.set(previous)
        }
    }
}
