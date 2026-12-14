-- ============================================================================
-- CalcLogic Extended Theories SQL Script (Idempotent, PostgreSQL 9.6+)
-- Adds:
--   84  Group Theory            (includes 1 Predicate Logic)
--   85  Ring Theory             (includes 84 Group Theory, 1 Predicate Logic)
--   87  Field Theory            (includes 85 Ring Theory)
--   201 Real Analysis           (includes 87 Field Theory)
--   202 Hoare Logic & wp        (includes 1 Predicate Logic)
--   203 Linear Algebra          (includes 87 Field Theory)
--   204 Category Theory         (includes 1 Predicate Logic)
--
-- Safe to run multiple times (ON CONFLICT DO NOTHING). Does not alter existing
-- users, theorems, or solutions.
-- ============================================================================

BEGIN;

-- 1. Theories
INSERT INTO userdb.teoria (id, nombre) VALUES
    (84,  'Group Theory'),
    (85,  'Ring Theory'),
    (87,  'Field Theory'),
    (201, 'Real Analysis'),
    (202, 'Hoare Logic & wp'),
    (203, 'Linear Algebra'),
    (204, 'Category Theory')
ON CONFLICT (id) DO NOTHING;

-- 2. Theory Inclusions (DAG: padreid -> hijoid)
INSERT INTO userdb.incluye (padreid, hijoid) VALUES
    (1,  84),
    (84, 85),
    (1,  85),
    (85, 87),
    (87, 201),
    (1,  202),
    (87, 203),
    (1,  204)
ON CONFLICT DO NOTHING;

-- 3. Symbols
-- Group Theory (84)
INSERT INTO userdb.simbolo (id, notacion_latex, argumentos, esinfijo, asociatividad, precedencia, notacion, teoriaid, tipo) VALUES
    (840, '\bullet', 2, true,  3, 7, '%(a2) %(op) %(a1)', 84, 't->t->t'),
    (841, 'e',       0, false, 3, 3, '%(op)',             84, 't'),
    (842, '^{-1}',   1, false, 3, 10, '%(a1)%(op)',       84, 't->t')
ON CONFLICT (id) DO NOTHING;

-- Ring Theory (85) — matches dbSetTheoryArithmetic.sql symbol IDs
INSERT INTO userdb.simbolo (id, notacion_latex, argumentos, esinfijo, asociatividad, precedencia, notacion, teoriaid, tipo) VALUES
    (86, '+', 2, false, 3, 6,  '%(aa2) %(op) %(a1)', 85, 't->t->t'),
    (88, '*', 2, true,  0, 7,  '%(aa2) %(op) %(a1)', 85, 't->(t->t)'),
    (89, '0', 0, false, 3, 3,  '%(op)',              85, 't'),
    (90, '1', 0, false, 3, 3,  '%(op)',              85, 't'),
    (91, '-', 1, false, 3, 10, '%(op) %(a1)',        85, 't->t'),
    (92, '-', 2, false, 3, 11, '%(a2) %(op) %(a1)',  85, 't->t->t'),
    (93, '^', 2, false, 3, 12, '%(a2)^{%(na1)}',     85, 't->t->t')
ON CONFLICT (id) DO NOTHING;

-- Real Analysis (201)
INSERT INTO userdb.simbolo (id, notacion_latex, argumentos, esinfijo, asociatividad, precedencia, notacion, teoriaid, tipo) VALUES
    (2001, '|\cdot|', 1, false, 3, 9, '|%(na1)|',           201, 't->t'),
    (2002, '\leq',    2, true,  3, 4, '%(a2) %(op) %(a1)',  201, 't->t->p'),
    (2003, '<',       2, true,  3, 4, '%(a2) %(op) %(a1)',  201, 't->t->p'),
    (2004, '\sup',    1, false, 3, 9, '\sup(%(na1))',       201, 't->t')
ON CONFLICT (id) DO NOTHING;

-- Hoare Logic & Weakest Precondition (202) — multi-sorted: Prog vs p
-- Note: CalcLogic curries binary ops as App(App(op, arg2), arg1), so wp(S, Q) has type p->Prog->p.
INSERT INTO userdb.simbolo (id, notacion_latex, argumentos, esinfijo, asociatividad, precedencia, notacion, teoriaid, tipo) VALUES
    (2101, '\text{wp}',               2, false, 3, 9, '\text{wp}(%(na2), %(na1))',                202, 'p->Prog->p'),
    (2102, ';',                       2, true,  3, 6, '%(a2) %(op) %(a1)',                        202, 'Prog->Prog->Prog'),
    (2103, '\mathbf{skip}',           0, false, 3, 3, '%(op)',                                    202, 'Prog'),
    (2104, '\mathbf{abort}',          0, false, 3, 3, '%(op)',                                    202, 'Prog'),
    (2105, '\{\cdot\}\cdot\{\cdot\}', 3, false, 3, 8, '\{%(na3)\}~%(na2)~\{%(na1)\}',             202, 'p->Prog->p->p'),
    (2106, '\mathbf{while}',          2, false, 3, 8, '\mathbf{while}~%(na2)~\mathbf{do}~%(na1)', 202, 'Prog->p->Prog')
ON CONFLICT (id) DO NOTHING;

-- Linear Algebra (203) — multi-sorted: Vec vs Field scalar sort t (inherited from Field Theory 87)
INSERT INTO userdb.simbolo (id, notacion_latex, argumentos, esinfijo, asociatividad, precedencia, notacion, teoriaid, tipo) VALUES
    (2201, '\oplus',                   2, true,  3, 6, '%(a2) %(op) %(a1)',                   203, 'Vec->Vec->Vec'),
    (2202, '\odot',                    2, true,  3, 7, '%(a2) %(op) %(a1)',                   203, 'Vec->t->Vec'),
    (2203, '\vec{0}',                  0, false, 3, 3, '%(op)',                               203, 'Vec'),
    (2204, '\ominus',                  1, false, 3, 10, '%(op) %(a1)',                        203, 'Vec->Vec'),
    (2205, '\langle\cdot,\cdot\rangle', 2, false, 3, 9, '\langle %(na2), %(na1) \rangle',     203, 'Vec->Vec->t')
ON CONFLICT (id) DO NOTHING;

-- Category Theory (204) — multi-sorted: Obj vs Mor
INSERT INTO userdb.simbolo (id, notacion_latex, argumentos, esinfijo, asociatividad, precedencia, notacion, teoriaid, tipo) VALUES
    (2301, '\circ',        2, true,  3, 7, '%(a2) %(op) %(a1)',    204, 'Mor->Mor->Mor'),
    (2302, '\mathrm{id}',  1, false, 3, 9, '\mathrm{id}_{%(na1)}', 204, 'Obj->Mor'),
    (2303, '\mathrm{dom}', 1, false, 3, 9, '\mathrm{dom}(%(na1))', 204, 'Mor->Obj'),
    (2304, '\mathrm{cod}', 1, false, 3, 9, '\mathrm{cod}(%(na1))', 204, 'Mor->Obj')
ON CONFLICT (id) DO NOTHING;

COMMIT;
