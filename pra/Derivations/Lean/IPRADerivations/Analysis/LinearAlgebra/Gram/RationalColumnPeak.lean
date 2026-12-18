import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMetricCaps
import IPRADerivations.Analysis.Optimization.RationalIntervalMaximum

/-! # Compute the least common squared length bound on a nonempty column list -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE)
open RationalDivision (rationalEq_symm)
open RationalIntervalMaximum (peak point upper attained in_range subst_peak)
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalOrthogonalBasis (metricGram_diag_eq_quadForm subst_colVec)
open RationalPositiveDefiniteInverse (rationalLE_of_rationalEq_left subst_quadForm)
open RationalSpectralAndTraceBounds (diagEntryBody)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G V m k i a : PTm n}

def columnPeak (G V m k : PTm n) := peak diagEntryBody zero k (metricGram G V m k)
ipra_subst columnPeak

theorem diagonal_at (H i : PTm n) :
    Γ ⊢[PRAAx] inst2 diagEntryBody i H ≐ cell H i i := by
  ipra_eval [diagEntryBody]

theorem diagonal_upper (H : PTm n) (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] rationalLE (cell H i i) (peak diagEntryBody zero k H) :=
  rationalLE_congr (diagonal_at _ _) (.eqRefl _) (upper _ _ (zero_le _) hi)

theorem peak_cap (G V m k : PTm n) :
    Γ ⊢[PRAAx] columnCap G V m k (columnPeak G V m k) := by
  unfold columnCap
  ipra_enter [hi] using [subst_columnPeak,subst_rationalLE,subst_quadForm,subst_colVec]
  exact rationalLE_of_rationalEq_left (metricGram_diag_eq_quadForm _ _ _ _ _ hi) (diagonal_upper _ hi)

theorem peak_le (hk : Γ ⊢[PRAAx] le one k) (cap : Γ ⊢[PRAAx] columnCap G V m k a) :
    Γ ⊢[PRAAx] rationalLE (columnPeak G V m k) a := by
  let H := metricGram G V m k
  have hi := (in_range (Γ := Γ) (r := zero) (N := k) diagEntryBody H hk).andE₂
  have eq := (attained (Γ := Γ) (r := zero) (N := k) diagEntryBody H hk).eqTrans (diagonal_at _ _)
  exact rationalLE_congr eq.eqSymm (.eqRefl _)
    (rationalLE_of_rationalEq_left (rationalEq_symm (metricGram_diag_eq_quadForm G V m k _ hi))
      (column_cap_at cap hi))

#print axioms peak_cap
#print axioms peak_le

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
