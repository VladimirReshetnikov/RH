import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ProgrammedEulerWeight

/-! # The full sieve covers the requested dyadic interval

The estimate works for arbitrary rank, capacity and discrepancy
parameters. Only the degree needs to be positive. -/

set_option autoImplicit false
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open DeterminantErrorSchedule (exponent)
open GaussianCharacteristicSensitivity (sensitivity)

theorem dyadic_le_sieveCutoff {Γ : List (Fm PTm 1)} {d r L C Z : PTm 1}
    (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] le (pw two L) (sieveCutoff r d L C Z) := by
  refine pw_le_pw_exp Common.one_le_two ?_
  let m := num 12 * d * L
  have hm : Γ ⊢[PRAAx] le L m :=
    le_trans (by ipra_le! : Γ ⊢[PRAAx] le L (num 12 * one * L))
      (mul_le_mul_right _ (mul_le_mul_left _ hd))
  have hv : Γ ⊢[PRAAx] le one (exponent (pw two (d*r)) (sensitivity r (m*Z)) C m) := by
    unfold exponent
    exact le_trans (by ipra_le! : Γ ⊢[PRAAx] le one (num 10)) (le_add_right _ _)
  exact le_trans hm (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left _ hv))

#print axioms dyadic_le_sieveCutoff

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
