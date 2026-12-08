# `IPRABridge` modules

Back to [`Lean/README.md`](../README.md) and [Bridge README](../../README.md).

These 19 Lean modules implement proof transport between Foundation's `DiophantineConsistency.IPRAStandardTheory.standardTheory` and `ConciseIPRA`'s `Prf PRAAx`, routed through Foundation's equality-only reference theory.

## Module groups

| Group | Modules | Role |
|---|---|---|
| Syntax & normalization | [`Syntax.lean`](Syntax.lean), [`SyntaxNormalization.lean`](SyntaxNormalization.lean), [`CodeNormalization.lean`](CodeNormalization.lean), [`FoundationNormalization.lean`](FoundationNormalization.lean), [`ReferenceNormalization.lean`](ReferenceNormalization.lean) | Translation of PR codes, terms, and quantifier-free formulas; normalization of positive-arity zero symbols and round-trip syntactic identities. |
| Logic & axiom transport | [`HilbertLogic.lean`](HilbertLogic.lean), [`ConciseAxiomImages.lean`](ConciseAxiomImages.lean), [`ReferenceAxiomImages.lean`](ReferenceAxiomImages.lean), [`ConciseToFoundationLogic.lean`](ConciseToFoundationLogic.lean) | Natural-deduction / Hilbert proof-rule transport and derivations of the translated arithmetic axioms in each target theory. |
| Closed theorem transport | [`ConciseToFoundation.lean`](ConciseToFoundation.lean), [`FoundationToConcise.lean`](FoundationToConcise.lean), [`Standard.lean`](Standard.lean) | Closed sentence transports (`conciseToStandard`, `standardToConcise`, `conciseProvable_iff`, `standardProvable_iff`). |
| Arithmetic & order comparisons | [`ArithmeticSymbols.lean`](ArithmeticSymbols.lean), [`BoundedSearch.lean`](BoundedSearch.lean), [`ComparisonBits.lean`](ComparisonBits.lean), [`OrderSymbols.lean`](OrderSymbols.lean), [`OrderRoundtrip.lean`](OrderRoundtrip.lean) | Provable comparisons between Foundation arithmetic/order/bounded-search symbols and their shared `ConciseIPRA` counterparts (`standardOrderRoundtrip`; see [`../../SYMBOLS.md`](../../SYMBOLS.md)). |
| Open & scoped sequents | [`OpenSequents.lean`](OpenSequents.lean), [`ScopedSequents.lean`](ScopedSequents.lean) | Local-hypothesis transports (`standardToConciseSequent`, `conciseToStandardSequent`) and finite-scope reflection (`scopedStandardSequent_iff`, `scopedStandardSequent_iff_closure`). |

## Checks

Regression and import-closure checks live in [`Checks/`](Checks/README.md).
