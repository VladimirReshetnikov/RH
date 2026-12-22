import Mathlib.Tactic.Ring

/-!
# Simp sets for certificate tactics

Definitions and evaluation lemmas that the certificate tactics of `Core/CertificateTactics` should see through:
tag a definition of a term (`@[ipra_defs] def dot …`, or `attribute [local ipra_defs] dot det` in a module that
uses it) and `ipra_lc`, `ipra_zle … with`, `ipra_absurd` unfold it before the ring identity is checked. A lemma
`toZ Γ (f …) = …` may be tagged in the same way.

`ipra_norm_extra` lets `Core/CertificateTactics` add slack and finite-sum rules to `ipra_norm`.
The attributes live here because Lean requires a separate module to use them.
-/

/-- Definitions unfolded, and evaluation lemmas used, by the certificate tactics. -/
register_simp_attr ipra_defs

/-- Additional evaluation rules available to `ipra_norm` with `Core/CertificateTactics`. -/
register_simp_attr ipra_norm_extra
