# Concise presentations of intuitionistic primitive recursive arithmetic

The [iPRA unification plan](../UNIFICATION-PLAN.md)
covers how the ordinary `Prf PRAAx` interface is shared
with other projects and how the scalar-calculus research and certificate
measurements are maintained.

This project collects the research packages that look for a very small
complete presentation of a theory bi-interpretable with full first-order
intuitionistic primitive recursive arithmetic (iPRA), and the Lean
formalization of the most concise of them.

**The article:** [concise_ipra.pdf](docs/Article/concise_ipra.pdf)

- [`docs/Article/`](docs/Article/README.md) is the unified article
  ([`concise_ipra.pdf`](docs/Article/concise_ipra.pdf)): the
  written mathematics of all delivered packages merged into eleven chapters,
  each result stated and proved once. New proposals are integrated there.
- [`Artifacts/`](Artifacts/README.md) holds the executable part of the delivered
  packages, one directory each: the Python proof checkers, certificates,
  fixtures and evidence. Their written reports are merged into the article
  and are not kept separately (they remain in the history of this
  repository). Frozen copies of other packages' sources and the larger
  matched controls that a package's own checkers supersede were deleted.
- [`Lean/`](Lean/README.md) is the Lean 4 formalization (`ConciseIPRA` Lake library; see [`Lean/ConciseIPRA/README.md`](Lean/ConciseIPRA/README.md)).

## The question

Every package measures a *complete standalone proof checker*: one Python
module that reads a JSON certificate and accepts exactly the theorems of the
presented calculus. The size coordinates are significant tokens, AST nodes and
UTF-8 bytes of the source after `ast.unparse` normalization (CPython 3.12.14);
gzip sizes are reported for information only. A presentation qualifies only if
its ordinary realization is bi-interpretable with iPRA with both numerical
domains whole, equality actual, and both composites the identity graph `x = y`.

## The native scalar core

All of the smallest checkers implement one calculus, the *native scalar core*
(the "Choice-DI calculus" of the reports). Its inventory is short.

**Terms.** One numerical sort:

    t ::= x | 0 | S(t) | I(n, a; u.h)

where only `u` is bound in `h`. The iterator satisfies

    I(0, a; u.h)    = a
    I(S(n), a; u.h) = h[I(n, a; u.h)/u]

**Formulas.** `A ::= (s = t) | Q_y A | D_{x,y} A`, with the designated
contradiction `0 = S(0)`. The ordinary readings are

    Q_y B(y)       :=  B(0) → ∀y B(y)
    D_{x,y} B(x,y) :=  ∃x (B(x,0) → ∀y B(x,y))

**Rules.**

| Rule | Premises | Conclusion |
| --- | --- | --- |
| Hyp | `A` retained in `Γ` | `Γ ⊢ A` |
| Tr | `Γ ⊢ s = t`, `Γ ⊢ F(s)` | `Γ ⊢ F(t)` for every native template `F` |
| QE | `Γ ⊢ Q_y B(y)`, `Γ ⊢ B(0)` | `Γ ⊢ B(t)` |
| DE | `Γ ⊢ D_{x,y} B`, and `Γ, Q_y B(b,y) ⊢ A` with `b` fresh | `Γ ⊢ A` |
| DI, case | `Γ, B(t,0) ⊢ B(t,S z)` with `z` fresh | `Γ ⊢ D_{x,y} B(x,y)` |
| DI, progress | `Γ, E(t,z) ⊢ E(t,S z)` with `z` fresh, `E` a literal equation | `Γ ⊢ D_{x,y} E(x,y)` |

together with the two computation equations. No other logical, successor,
equality or induction axiom is primitive: reflexivity comes from
`I(0, t; u.0) = t`, implication, conjunction, disjunction and the two
quantifiers are macros over `D` built from the selector
`C(v, a, b) := I(v, a; u.b)`, and numerical case distinction and induction for
equations are derived rules.


The Lean kernel weakens Tr to one-term crossed transport and DI-by-progress to direct closure `QI` while proving the same sequents (`iprf_iff_nprf`). For the full catalog of rule reductions, normal-form and clause variants, rule independence, and the ordinary realization `T_eq`, see [`CORE-VARIANTS.md`](CORE-VARIANTS.md).

## Subdirectories & catalogs

| Path | Contents |
|---|---|
| [`docs/`](docs/README.md) | Unified 814-page article ([`docs/Article/concise_ipra.pdf`](docs/Article/concise_ipra.pdf)) and incoming drop directory. |
| [`Artifacts/`](Artifacts/README.md) | 192 executable package directories (Python checkers, certificates, evidence). See [`Artifacts/PACKAGES.md`](Artifacts/PACKAGES.md) and [`Artifacts/INTAKE.md`](Artifacts/INTAKE.md). |
| [`Lean/`](Lean/README.md) | `ConciseIPRA` Lake library (114 modules) proving `Native ≡ T_eq ≡ iPRA` (`Prf PRAAx`), consistency, and dozens of alternative-calculus equivalences. See [`Lean/ConciseIPRA/README.md`](Lean/ConciseIPRA/README.md) and [`Lean/ConciseIPRA/RESULTS.md`](Lean/ConciseIPRA/RESULTS.md). |
| [`CORE-VARIANTS.md`](CORE-VARIANTS.md) | Detailed overview of weakened rules, zero/full normal forms, clause calculi, public languages, and independence results. |

## Lean formalization

Build from the RH repository root with `leap build ConciseIPRA` or `lake build ConciseIPRA`. The library defines `Prf PRAAx` (ordinary iPRA, used across [`../Derivations/`](../Derivations/README.md)), `T_eq`, and the native scalar core `NPrf`, and proves `native_iff_pra`, `pra_iff_native`, and consistency without `sorry` or extra axioms. See [`Lean/ConciseIPRA/README.md`](Lean/ConciseIPRA/README.md) for the module layers and [`Lean/ConciseIPRA/RESULTS.md`](Lean/ConciseIPRA/RESULTS.md) for the full results table, proposal status, and open questions.
