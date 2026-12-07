import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SemanticForwardCharacters
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SemanticConverse

/-!
# The standard truth of the arithmetic sentence implies the analytic Dirichlet GRH

The main theorem `dirichlet_grh_of_literal_grh` is an ordinary Lean implication

    naturalTerms.Holds RiemannIPRA.GRH Fin.elim0 → SemanticConverse.UsualDirichletGRH

whose only hypothesis is the truth of the literal arithmetic sentence `RiemannIPRA.GRH` in the standard
natural numbers. Its conclusion is the usual half-plane statement: for every modulus `N ≥ 1` and every
Dirichlet character `χ` modulo `N` (primitive or not), `L(s, χ) ≠ 0` for `1/2 < re s`, except at the
pole `s = 1` of the principal character.

The proof does not use any proof of GRH. Its steps are:

* `SemanticForwardProgram`, `SemanticForwardLogGaps`, `SemanticForwardChebyshev`: the literal sentence
  bounds the dyadic gaps `A(K) - 2 A(K / 2)` of the summatory function `A` of `gcd(m, n - 1) * Λ(n)` by
  `40000 (m + 1)^4 √K (log K)^2` for `K ≥ 200` (`dyadic_gap_bound`);
* `SemanticForwardDirichlet`, `SemanticForwardDyadic`, `SemanticForwardMellin`: a bound
  `A(K) - 2 A(K / 2) = O(K^r)` for every `r > 1/2` excludes the zeros with `1/2 < re s < 1` of every
  Dirichlet `L`-function of a character modulo a divisor of `m`
  (`LFunction_ne_zero_of_dyadic_isBigO`);
* `SemanticForwardCharacters`: the choice `m = N` covers every character modulo `N`, and Mathlib's
  `DirichletCharacter.LFunction_ne_zero_of_one_le_re` covers `1 ≤ re s`
  (`LFunction_ne_zero_of_literal_grh`).

This module only restates that result with the definition `SemanticConverse.UsualDirichletGRH`; the
converse interpretation is imported for that definition and for the equivalence
`literal_grh_iff_dirichlet_grh`, and is not used in the proof of the forward implication.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SemanticForward

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (naturalTerms)
open SemanticForwardCharacters (LFunction_ne_zero_of_literal_grh)
open SemanticConverse (UsualDirichletGRH literal_grh_of_dirichlet_grh)

/-- **The forward semantic interpretation.** If the literal arithmetic sentence `RiemannIPRA.GRH` is
true in the standard natural numbers, then the usual analytic Dirichlet GRH holds: for every modulus
`N ≥ 1`, every Dirichlet character `χ` modulo `N` and every `s` with `1/2 < re s`, `L(s, χ) ≠ 0`,
except at the pole `s = 1` of the principal character. The truth of the literal sentence is the only
hypothesis. -/
theorem dirichlet_grh_of_literal_grh :
    naturalTerms.Holds RiemannIPRA.GRH Fin.elim0 → UsualDirichletGRH :=
  fun h N _ χ _ hs hpole => LFunction_ne_zero_of_literal_grh h N χ hs hpole

/-- The literal arithmetic sentence `RiemannIPRA.GRH` is true in the standard natural numbers exactly
when the usual analytic Dirichlet GRH holds. -/
theorem literal_grh_iff_dirichlet_grh :
    naturalTerms.Holds RiemannIPRA.GRH Fin.elim0 ↔ UsualDirichletGRH :=
  ⟨dirichlet_grh_of_literal_grh, literal_grh_of_dirichlet_grh⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SemanticForward
