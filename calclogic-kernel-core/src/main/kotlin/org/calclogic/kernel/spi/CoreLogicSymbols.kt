package org.calclogic.kernel.spi

/**
 * Canonical catalog of CalcLogic's fixed core logical symbols (ids <= 15 and quantifier 62).
 *
 * Keeping the exact numeric IDs of CalcLogic's equational logic preserves 1-to-1 compatibility
 * with existing databases (`calclogicSepDic24.sql`) while removing hardcoded DB assumptions
 * from the kernel. Theory-specific mathematical symbols (id > 15, excluding 62) are loaded
 * dynamically through [SymbolRegistry].
 */
object CoreLogicSymbols {
    const val META_EQ: Int = 0
    const val EQUIV: Int = 1
    const val IMP: Int = 2
    const val CONSEQ: Int = 3
    const val OR: Int = 4
    const val AND: Int = 5
    const val INEQUIV: Int = 6
    const val NOT: Int = 7
    const val TRUE: Int = 8
    const val FALSE: Int = 9
    const val APP_DOT: Int = 10
    const val TERM_NEQ: Int = 12
    const val STAR_OP: Int = 13
    const val TERM_EQ: Int = 15
    const val QUANTIFIER: Int = 62

    const val PREDICATE_LOGIC_THEORY_ID: Int = 1

    @JvmStatic
    fun isCoreSymbolId(id: Int): Boolean = id <= 15 || id == QUANTIFIER

    @JvmStatic
    fun defaultDefinitions(): List<SymbolDef> = listOf(
        SymbolDef(EQUIV, "p->p->p", "\\equiv", 2, true, 4, 1, "%(a2) %(op) %(a1)", PREDICATE_LOGIC_THEORY_ID),
        SymbolDef(IMP, "p->p->p", "\\Rightarrow", 2, true, 3, 2, "%(a2) %(op) %(aa1)", PREDICATE_LOGIC_THEORY_ID),
        SymbolDef(CONSEQ, "p->p->p", "\\Leftarrow", 2, true, 0, 2, "%(aa2) %(op) %(a1)", PREDICATE_LOGIC_THEORY_ID),
        SymbolDef(OR, "p->p->p", "\\vee", 2, true, 4, 3, "%(a2) %(op) %(a1)", PREDICATE_LOGIC_THEORY_ID),
        SymbolDef(AND, "p->p->p", "\\wedge", 2, true, 4, 3, "%(a2) %(op) %(a1)", PREDICATE_LOGIC_THEORY_ID),
        SymbolDef(INEQUIV, "p->p->p", "\\not\\equiv", 2, true, 3, 4, "%(a2) %(op) %(a1)", PREDICATE_LOGIC_THEORY_ID),
        SymbolDef(NOT, "p->p", "\\neg", 1, false, 1, 5, "%(op) %(aa1)", PREDICATE_LOGIC_THEORY_ID),
        SymbolDef(TRUE, "p", "true", 0, false, 0, 0, "%(op)", PREDICATE_LOGIC_THEORY_ID),
        SymbolDef(FALSE, "p", "false", 0, false, 0, 0, "%(op)", PREDICATE_LOGIC_THEORY_ID),
        SymbolDef(APP_DOT, "(x0->x1)->x0->x1", " ", 2, false, 3, 7, "%(aa1) . %(a2)", PREDICATE_LOGIC_THEORY_ID),
        SymbolDef(TERM_NEQ, "t->t->p", "\\neq", 2, false, 3, 7, "%(na2) %(op) %(na1)", PREDICATE_LOGIC_THEORY_ID),
        SymbolDef(STAR_OP, "x1->x1->x1", "\\star", 2, false, 3, 9, "%(na2) %(op) %(na1)", PREDICATE_LOGIC_THEORY_ID),
        SymbolDef(TERM_EQ, "t->t->p", "=", 2, false, 3, 7, "%(na2) %(op) %(na1)", PREDICATE_LOGIC_THEORY_ID),
        SymbolDef(QUANTIFIER, "(x0->x0->x0)->(x1->p)->(x1->x0)->x0", " ", 3, false, 0, 0, "(\\%(op) %(v1) | %(na2) : %(na1))", PREDICATE_LOGIC_THEORY_ID)
    )
}
