import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalColumnPeak
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalOrbitMass

/-! # Reduce all dual coordinate tests to the product of two maxima -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12500

namespace LeanProofs.IPRA.Analysis.RationalColumnMass

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalLE subst_rationalLE transitive)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (rationalEq_multiply_congr rationalEq_refl)
open RationalIndependentColumns (columnPeak subst_columnPeak peak_cap column_cap_at
  diagonal_upper diagonal_at isometries)
open RationalIntervalMaximum (peak subst_peak attained in_range)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalOrthogonalBasis (colVec subst_colVec metricGram_diag_eq_quadForm)
open RationalPositiveDefiniteInverse (quadForm subst_quadForm ratInv subst_ratInv
  quadForm_nonneg inv_quadForm_nonneg bilinearForm_stdBasisVec rationalLE_mul_nonneg
  rationalLE_of_rationalEq_right rationalLE_of_rationalEq_left)
open RationalSpectralAndTraceBounds (diagEntryBody)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G B m k a j i : PTm n}

def dualPeak (G m : PTm n) := peak diagEntryBody zero m (ratInv G m)

def boxCost (G B m k : PTm n) := multiply (columnPeak G B m k) (dualPeak G m)

ipra_subst dualPeak
ipra_subst boxCost

theorem entry_bound (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] rationalLE (multiply (quadForm G (colVec B m j) m) (cell (ratInv G m) i i))
      (boxCost G B m k) := by
  refine rationalLE_mul_nonneg (quadForm_nonneg _ _ _ sym piv) ?_
    (column_cap_at (peak_cap _ _ _ _) hj) (diagonal_upper _ hi)
  exact rationalLE_of_rationalEq_right (bilinearForm_stdBasisVec _ _ _ _ hi hi)
    (inv_quadForm_nonneg _ _ _ sym piv)

theorem box_of_cost (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (h : Γ ⊢[PRAAx] rationalLE (boxCost G B m k) (multiply a a)) :
    Γ ⊢[PRAAx] box G B m k a := by
  unfold box fits
  ipra_enter [hj,hi] with [sym,piv,h] using [subst_rationalLE,subst_symmetric,
    subst_positivePivots,subst_boxCost,subst_multiply,subst_ratInv,subst_quadForm,subst_cell,subst_colVec]
  exact transitive (entry_bound sym piv hi hj) h

theorem cost_of_box (hm : Γ ⊢[PRAAx] le one m) (hk : Γ ⊢[PRAAx] le one k)
    (h : Γ ⊢[PRAAx] box G B m k a) :
    Γ ⊢[PRAAx] rationalLE (boxCost G B m k) (multiply a a) := by
  let H := metricGram G B m k
  let R := ratInv G m
  have hi := (in_range (r := zero) diagEntryBody R hm).andE₂
  have hj := (in_range (r := zero) diagEntryBody H hk).andE₂
  have ei := (attained (r := zero) diagEntryBody R hm).eqTrans (diagonal_at _ _)
  have ej := (attained (r := zero) diagEntryBody H hk).eqTrans (diagonal_at _ _)
  have col : Γ ⊢[PRAAx] fits G B m (RationalIntervalMaximum.point diagEntryBody zero k H) a := by
    ipra_elim h at (RationalIntervalMaximum.point diagEntryBody zero k H) with [hj] using [box,subst_fits]
  have e := rationalLE_of_rationalEq_left
    (rationalEq_multiply_congr (RationalDivision.rationalEq_symm (metricGram_diag_eq_quadForm G B m k _ hj))
      (rationalEq_refl _)) (fits_at col hi)
  exact RationalArgmin.rationalLE_congr (RationalAlgebra.multiply_congr ej ei).eqSymm (.eqRefl _) e

#print axioms entry_bound
#print axioms box_of_cost
#print axioms cost_of_box

end LeanProofs.IPRA.Analysis.RationalColumnMass
