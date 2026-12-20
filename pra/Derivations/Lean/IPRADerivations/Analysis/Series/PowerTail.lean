import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SumIntegralComparisons

/-!
# Integral bound for the tail of a real p-series
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis

/-- Bound the terms strictly after N by integrating the decreasing power from N. -/
theorem tsum_nat_rpow_tail_le {N : ℕ} (hN : 0 < N) {p : ℝ} (hp : p < -1) :
    (∑' n : ℕ, ((n + N + 1 : ℕ) : ℝ) ^ p) ≤ -(N : ℝ) ^ (p + 1) / (p + 1) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have ha := Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (hp.le.trans (neg_nonpos.2 zero_le_one))
  exact (AntitoneOn.tsum_comp_add_le_integral N (ha.mono (Set.Ici_subset_Ioi.2 hN'))
    (integrableOn_Ioi_rpow_of_lt hp hN')
    (fun _ hx => Real.rpow_nonneg (hN'.trans hx).le _)).trans_eq (integral_Ioi_rpow_of_lt hp hN')

end LeanProofs.IPRA.Analysis
