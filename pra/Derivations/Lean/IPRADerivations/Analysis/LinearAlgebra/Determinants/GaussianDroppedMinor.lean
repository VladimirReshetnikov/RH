import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianColumnElimination
import IPRADerivations.Analysis.LinearAlgebra.Determinants.Expansions.GaussianScalarDeterminantLaplace
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalSingleTerm

/-! Eliminate the last coordinate of a square Gaussian table and read the
ordered minor. The pivot stays on both sides of the determinant identity,
so it can be zero and the original table can have just one column. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.Analysis.GaussianColumnElimination

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationDeletion (slot_after)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (qmul qzero canonical_congr qmul_canonical)
open GaussianRationalMetric (qsub)
open GaussianRationalReciprocal (power)
open GaussianRationalSingleTerm (othersZero sum_single)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_right)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qmul_zero_right)
open GaussianScalarDeterminant (scalarDet)
open GaussianScalarDeterminantLaplace
  (expansionBody expansion_body_at last_row_expansion summand rowWeight unitSign)
open GaussianScalarDeterminantLastRowProduct (minorTable minor_lookup cell_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m i j : PTm n}

/-- Drop the pivot column and last row, retaining the original order. -/
def dropped (A m : PTm n) := minorTable (eliminate A (entry A m) m) m zero

ipra_subst dropped

theorem dropped_at (A : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (dropped A m) i j ≐
      qsub (qmul (cell A m zero) (cell A i (succ j))) (qmul (cell A m (succ j)) (cell A i zero)) :=
  (minor_lookup _ _ _ _ _ hi hj).eqTrans
    ((cell_congr (.eqRefl _) (.eqRefl _) (slot_after zero j (zero_le _))).eqTrans
      (scaled_column A (entry A m) (lt_of_lt_of_le hi (le_succ_self _))
        (Order.succ_le_succ hj) (PRA.succNeZero _)))

theorem off_pivot (A : PTm n) (hj : Γ ⊢[PRAAx] lt j (succ m)) (hne : Γ ⊢[PRAAx] neg (j ≐ zero)) :
    Γ ⊢[PRAAx] cell (eliminate A (entry A m) m) m j ≐ qzero := by
  refine (scaled_column A (entry A m) (le_refl _) hj hne).eqTrans ?_
  change Γ ⊢[PRAAx] qsub (qmul (cell A m zero) (cell A m j))
    (qmul (cell A m j) (cell A m zero)) ≐ qzero
  ipra_gauss_eq

private theorem sole_term (A m : PTm n) :
    Γ ⊢[PRAAx] scalarDet (eliminate A (entry A m) m) (succ m) ≐
      summand (eliminate A (entry A m) m) m zero := by
  let B := eliminate A (entry A m) m
  have h := expansion_body_at (Γ := Γ) B m zero
  refine (last_row_expansion B m).eqTrans
    ((sum_single expansionBody (succ m) zero (pairT B m) (Order.lt_succ_of_le (zero_le _))
      ?_ (canonical_congr h (qmul_canonical _ _))).eqTrans h)
  dsimp only [B]
  unfold othersZero
  ipra_enter [hj,hne]
  exact (expansion_body_at _ _ _).eqTrans ((qmul_congr
    ((qmul_congr (.eqRefl _) (off_pivot _ hj hne)).eqTrans (qmul_zero_right _))
    (.eqRefl _)).eqTrans (qmul_zero_left _))

/-- For a square table of size m+1, expansion at (m,0) has sign (−1)^m. -/
theorem dropped_det (A m : PTm n) :
    Γ ⊢[PRAAx] qmul (power (cell A m zero) m) (scalarDet A (succ m)) ≐
      qmul (qmul (unitSign m) (cell A m zero)) (scalarDet (dropped A m) m) := by
  refine (determinant A (entry A m) m).eqSymm.eqTrans
    ((sole_term A m).eqTrans (qmul_congr ?_ (.eqRefl _)))
  unfold rowWeight
  ipra_rw [add_zero m]
  exact (qmul_congr (.eqRefl _) (pivot_column A (entry A m) (le_refl _))).eqTrans
    (qmul_recode_right _ _)

#print axioms dropped_at
#print axioms off_pivot
#print axioms dropped_det

end LeanProofs.IPRA.Analysis.GaussianColumnElimination
