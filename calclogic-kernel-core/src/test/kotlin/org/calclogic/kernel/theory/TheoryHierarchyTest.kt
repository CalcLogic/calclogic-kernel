package org.calclogic.kernel.theory

import org.junit.jupiter.api.Assertions.assertEquals
import org.junit.jupiter.api.Assertions.assertFalse
import org.junit.jupiter.api.Assertions.assertThrows
import org.junit.jupiter.api.Assertions.assertTrue
import org.junit.jupiter.api.Test

class TheoryHierarchyTest {

    @Test
    fun `multi-level chain computes full transitive closure`() {
        val h = TheoryHierarchy()
        h.addInclusion(1, 2) // Predicate Logic -> Groups
        h.addInclusion(2, 3) // Groups -> Rings
        h.addInclusion(3, 4) // Rings -> Fields

        assertEquals(
            setOf(1 to 2, 1 to 3, 2 to 3, 1 to 4, 2 to 4, 3 to 4),
            h.allPairs()
        )
        assertEquals(setOf(4, 3, 2, 1), h.visibleTheoryIds(4))
        assertTrue(h.includes(1, 4))
        assertFalse(h.includes(4, 1))
    }

    @Test
    fun `diamond hierarchy deduplicates shared ancestors`() {
        val h = TheoryHierarchy()
        h.addInclusion(1, 2)
        h.addInclusion(1, 3)
        h.addInclusion(2, 4)
        val newlyAdded = h.addInclusion(3, 4)

        assertEquals(setOf(3 to 4), newlyAdded)
        assertEquals(setOf(1 to 2, 1 to 3, 1 to 4, 2 to 4, 3 to 4), h.allPairs())
    }

    @Test
    fun `adding parent to existing subtree propagates to all descendants`() {
        val h = TheoryHierarchy()
        h.addInclusion(2, 3)
        h.addInclusion(3, 4)
        val newlyAdded = h.addInclusion(1, 2)

        assertEquals(setOf(1 to 2, 1 to 3, 1 to 4), newlyAdded)
        assertEquals(setOf(2 to 3, 2 to 4, 3 to 4, 1 to 2, 1 to 3, 1 to 4), h.allPairs())
    }

    @Test
    fun `self-inclusion and cycles are rejected without mutating graph`() {
        val h = TheoryHierarchy()
        assertThrows(IllegalArgumentException::class.java) { h.addInclusion(1, 1) }

        h.addInclusion(1, 2)
        h.addInclusion(2, 3)
        val snapshot = h.allPairs()

        assertThrows(IllegalArgumentException::class.java) { h.addInclusion(3, 1) }
        assertEquals(snapshot, h.allPairs())
    }
}
