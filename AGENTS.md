# CalcLogic Kernel — Agent & Contributor Guidelines

This repository contains the **decoupled equational proof assistant kernel** for **CalcLogic** (Universidad Simón Bolívar).

## Architecture & Module Boundaries

The project is a multi-module Maven build targeting **JVM 8 bytecode** (`source/target = 1.8`, Kotlin `jvmTarget = 1.8`) so that the same JARs can be consumed by both the legacy Java 8 web application (`miniproyectoSepDic2017`) and modern Java 21 / Spring Boot 3 services or CLIs.

1. **`calclogic-kernel-core` (Trusted Computing Base — TCB):**
   - `org.calclogic.kernel.spi`: Pure Kotlin interfaces and data classes (`SymbolDef`, `SymbolRegistry`, `TheoremRef`, `TheoremRegistry`, `AbbreviationDef`, `AbbreviationRegistry`, `TheoryContext`, `InMemoryTheoryContext`, `CoreLogicSymbols`, `CorePropositionalLibrary`).
   - `org.calclogic.kernel.theory`: Pure DAG logic for hierarchical theory inclusion (`TheoryHierarchy`: transitive closure, cycle rejection, visibility scope).
   - `org.calclogic.kernel.lambdacalculo`: Combinator calculus (Broda–Damas), type inference, `TypedTerm` verifier, `DeductionTransformer` (DE), and `ProofAnalogyEngine`.
   - `org.calclogic.kernel.parse`: ANTLR parsers for combinators, terms, types, and proof method trees.

2. **`calclogic-kernel-proof`:**
   - `org.calclogic.kernel.tactic`: LCF-style tactic abstractions (`Goal`, `ProofArtifact`, `TacticResult`, `Tactic`).
   - `org.calclogic.kernel.proof`: Equational proof methods (`DS`, `DT`, `SL`, `SR`, `DE`, `AI`, `CA`, `MI`, `CO`, `CR`, `GE`, `WI`, `WL`, `WR`, `TL`, `TR`, `EL`, `ER`).

3. **`calclogic-kernel-cli`:**
   - `org.calclogic.kernel.cli`: Standalone proof verifier and SQL/JSON regression harness.

## Strict Kernel Invariants

- **Zero framework or DB coupling:** No `org.springframework.*`, `org.hibernate.*`, `javax.persistence.*`, `javax.servlet.*`, JDBC, or SQL dependencies anywhere in `core` or `proof`.
- **de Bruijn criterion:** No tactic or proof method may close a goal without producing a kernel-verified `TypedTerm` checked by `TypedApp` / `Typed*` constructors.
- **Self-contained core logic:** Internal structural axioms used by `TypedM` and `DeductionTransformer` are always resolved from `CorePropositionalLibrary` in memory — never queried from an external database.
- **No global mutable static state:** Pass `TheoryContext` explicitly. Do not introduce shared `static` registries (use `ThreadLocal` only as a temporary migration bridge where strictly required).
- **No HTML or JavaScript in the kernel:** Only plain `toString()` and pure LaTeX formatting (`toStringLaTeX`). Any web-specific HTML/JS decoration belongs in web adapters.
- **Hybrid Kotlin + Java conventions:** All new code (`spi`, `theory`, `tactic`, `cli`, and future DSL/elaborator) is written in Kotlin with null-safety and `@JvmOverloads` / `@JvmStatic` where helpful for Java interop. Existing migrated Java code uses strict UTF-8 encoding.

## Build & Test Commands

```powershell
$env:JAVA_HOME='C:\Users\Asus\scoop\apps\temurin8-jdk\current'
C:\Users\Asus\scoop\apps\maven\current\bin\mvn.cmd test
```
