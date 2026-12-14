import IPRADerivations.Algebra.FiniteSeries.GapCutoff

/-! # Compare any two sufficient truncations of a gap series

Extend both sums to a common upper bound. This permits a single
list of gaps to be used across several degrees, including degrees
below the length of the list. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem gap_series_agree (p F R S N A E Λ r d T a : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hA : Γ ⊢[PRAAx] jetVanish p F N A a)
    (hd : Γ ⊢[PRAAx] le N (a*pw p d)) (hT : Γ ⊢[PRAAx] le N (a*pw p T)) :
    Γ ⊢[PRAAx] gapSeries p F R S N A E Λ r d ≐ gapSeries p F R S N A E Λ r T := by
  have left := gap_series_cut p F R S N A E Λ r (d+T) d a hp hA hd (le_add_right d T)
  have right := gap_series_cut p F R S N A E Λ r (d+T) T a hp hA hT (le_add_left T d)
  exact left.eqSymm.eqTrans right

#print axioms gap_series_agree

end LeanProofs.IPRA.Algebra.FiniteSeries
