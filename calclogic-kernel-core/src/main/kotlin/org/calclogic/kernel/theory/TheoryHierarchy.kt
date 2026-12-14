package org.calclogic.kernel.theory

import java.util.ArrayDeque
import java.util.LinkedHashSet

/**
 * Pure DAG representation of hierarchical theory inclusions (e.g., Logic <= Groups <= Rings <= Fields)
 * maintaining the full transitive closure, rejecting cycles and self-inclusions, and computing
 * the exact visibility scope of any theory.
 *
 * Completely independent of PostgreSQL/Hibernate: both `InMemoryTheoryContext` and the legacy
 * `IncluyeManagerImpl` delegate their transitive-closure business logic here.
 */
class TheoryHierarchy(initialPairs: Collection<Pair<Int, Int>> = emptyList()) {

    private val pairs: MutableSet<Pair<Int, Int>> = LinkedHashSet()

    init {
        for ((parentId, childId) in initialPairs) {
            addInclusion(parentId, childId)
        }
    }

    /**
     * Adds `(parentId -> childId)` and returns the newly inserted transitive-closure pairs
     * (useful for persistence adapters that only need to INSERT missing rows).
     *
     * @throws IllegalArgumentException if `parentId == childId` or if the edge introduces a cycle.
     */
    fun addInclusion(parentId: Int, childId: Int): Set<Pair<Int, Int>> {
        if (parentId == childId) {
            throw IllegalArgumentException("A theory cannot include itself (id=$parentId)")
        }

        val ancestors = collectAncestors(parentId)
        if (childId in ancestors) {
            throw IllegalArgumentException(
                "Cyclic theory inclusion detected: theory $childId is already an ancestor of $parentId"
            )
        }

        val descendants = collectDescendants(childId)
        val newlyAdded = LinkedHashSet<Pair<Int, Int>>()
        for (anc in ancestors) {
            for (desc in descendants) {
                if (anc != desc) {
                    val edge = anc to desc
                    if (pairs.add(edge)) {
                        newlyAdded.add(edge)
                    }
                }
            }
        }
        return newlyAdded
    }

    /** Returns all stored `(parentId, childId)` transitive-closure pairs. */
    fun allPairs(): Set<Pair<Int, Int>> = pairs.toSet()

    /** Returns true if `childId` includes `parentId` (directly or transitively). */
    fun includes(parentId: Int, childId: Int): Boolean = (parentId to childId) in pairs

    /** Returns all theory IDs visible from `theoryId`: `theoryId` itself plus all its ancestors. */
    fun visibleTheoryIds(theoryId: Int): Set<Int> = collectAncestors(theoryId)

    /** Returns all ancestors of `startId` (including `startId`). */
    fun collectAncestors(startId: Int): Set<Int> {
        val visited = LinkedHashSet<Int>()
        val queue = ArrayDeque<Int>()
        visited.add(startId)
        queue.add(startId)
        while (queue.isNotEmpty()) {
            val current = queue.poll()
            for ((p, c) in pairs) {
                if (c == current && visited.add(p)) {
                    queue.add(p)
                }
            }
        }
        return visited
    }

    /** Returns all descendants of `startId` (including `startId`). */
    fun collectDescendants(startId: Int): Set<Int> {
        val visited = LinkedHashSet<Int>()
        val queue = ArrayDeque<Int>()
        visited.add(startId)
        queue.add(startId)
        while (queue.isNotEmpty()) {
            val current = queue.poll()
            for ((p, c) in pairs) {
                if (p == current && visited.add(c)) {
                    queue.add(c)
                }
            }
        }
        return visited
    }

    companion object {
        /**
         * Pure static helper computing the missing transitive-closure pairs to persist
         * when adding `(parentId -> childId)` on top of `existingPairs`.
         */
        @JvmStatic
        fun computePairsToAdd(
            existingPairs: Collection<Pair<Int, Int>>,
            parentId: Int,
            childId: Int
        ): Set<Pair<Int, Int>> {
            val hierarchy = TheoryHierarchy(existingPairs)
            return hierarchy.addInclusion(parentId, childId)
        }
    }
}
