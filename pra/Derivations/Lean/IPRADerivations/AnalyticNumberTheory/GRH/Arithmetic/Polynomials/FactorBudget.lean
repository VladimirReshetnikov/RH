import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Residue.ResidueWord

/-!
# GRH in iPRA, step 42: the factor budget, and GRH from the two ratio bounds

The degree bound for arbitrary monic polynomials is proved in `Algebra/PolynomialWords/FactorCount`.
With `F = X^m − 1`, whose lower word is `p ∸ 1` (`Algebra/PolynomialWords/RootDegreeReading.residue_eq`), this gives the
premise `factorWordBound` (`Algebra/PolynomialWords/CyclotomicWord.factor_word_bound`), derived in the empty context. So the closed
judgment `Prf PRAAx [] RiemannIPRA.GRH` follows from the two ratio bounds of the large range
alone (`grh_of_ratio_bounds_wide`), and from their classical-PRA derivations
(`grh_of_classical_ratio_bounds_wide`).
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage (primeCode)
open PacketLanguage
open LeanProofs.IPRA.Foundations.NegativeTranslation (CPRAAx qf_conservative)
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-! ## The endpoint -/

/-- The closed judgment from the two ratio bounds for `n > K(m)²` alone. -/
theorem grh_of_ratio_bounds_wide
    (forward : ([] : List (Fm PTm 2)) ⊢[PRAAx] largeRange ⟶ ratioForward)
    (backward : ([] : List (Fm PTm 2)) ⊢[PRAAx] largeRange ⟶ ratioBackward) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH :=
  grh_of_word_and_ratio_bounds_wide factor_word_bound forward backward

/-- The same from classical-PRA derivations of the two quantifier-free ratio bounds. -/
theorem grh_of_classical_ratio_bounds_wide
    (forward : ([] : List (Fm PTm 2)) ⊢[CPRAAx] largeRange ⟶ ratioForward)
    (backward : ([] : List (Fm PTm 2)) ⊢[CPRAAx] largeRange ⟶ ratioBackward) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH :=
  grh_of_ratio_bounds_wide (qf_conservative ⟨lt_QF _ _, le_QF _ _⟩ forward)
    (qf_conservative ⟨lt_QF _ _, le_QF _ _⟩ backward)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
