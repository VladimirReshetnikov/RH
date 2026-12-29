import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalConstantWeight
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixRedistribution
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixScalingLaws

/-! # Averaging weighted rows of a matrix array

When every row uses the same weights, one can average each column
first and then take the weighted sum. Both index ranges may be empty. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 18500

namespace LeanProofs.IPRA.Analysis.RationalMatrixAverages

open_ipra
open GaussianRationalFubini (rowBody columnBody row_entry column_entry)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_refl)
open RationalGreedySubspaceSelection (matSum matAvg subst_matAvg)
open RationalMatrixAlgebra
open RationalMatrixFamilies (agrees sum_agrees rowTotals columnTotals rowTotals_at columnTotals_at
  totalsData subst_totalsData matrix_fubini)
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_comm scaleMat_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def weightedRowsData (J w x m : PTm n) := pairT J (data w x m)

ipra_subst weightedRowsData [subst_data]

def weightedRows (c : PTm 2) (A : PTm 3) : PTm 2 :=
  let z := sndT (var 1)
  weighted c (rowBody A) (fstT (var 1)) (fstT z) (pairT (var 0) (fstT (sndT z))) (sndT (sndT z))

def columnAverages (A : PTm 3) : PTm 2 :=
  let z := sndT (var 1)
  matAvg (columnBody A) (fstT (var 1)) (pairT (var 0) (sndT z)) (fstT z)

theorem weightedRows_at (c : PTm 2) (A : PTm 3) (J w x m i : PTm n) :
    Γ ⊢[PRAAx] inst2 (weightedRows c A) i (weightedRowsData J w x m) ≐
      weighted c (rowBody A) J w (pairT i x) m := by
  ipra_eval [weightedRows,weightedRowsData,data,subst_weighted,subst_pairT]

theorem columnAverages_at (A : PTm 3) (I m x j : PTm n) :
    Γ ⊢[PRAAx] inst2 (columnAverages A) j (totalsData I m x) ≐
      matAvg (columnBody A) I (pairT j x) m := by
  ipra_eval [columnAverages,totalsData,subst_matAvg,subst_pairT]

private def weightedArray (c : PTm 2) (A : PTm 3) : PTm 3 :=
  let z := sndT (var 2)
  scaleMat (inst2 c (var 1) (fstT (var 2))) (inst3 A (var 0) (var 1) (fstT z)) (sndT z) (sndT z)

private theorem weightedArray_at (c : PTm 2) (A : PTm 3) (i j w x m : PTm n) :
    Γ ⊢[PRAAx] inst3 (weightedArray c A) i j (data w x m) ≐
      scaleMat (inst2 c j w) (inst3 A i j x) m m := by
  ipra_eval! [weightedArray,data,subst_scaleMat,subst_inst2,subst_inst3]

theorem sum_scaled {U V : PTm 2} {N a x y m : PTm n}
    (h : Γ ⊢[PRAAx] agrees U (weightedBody (var 1) V) N x (data a y m) m) :
    Γ ⊢[PRAAx] matEq (matSum U N x m) (scaleMat a (matSum V N y m) m m) m m := by
  refine matEq_trans (sum_agrees h) (weighted_constant (c := var 1) (N := N) (w := a) V y m ?_)
  unfold constantWeights
  ipra_enter [_hi] using [subst_rationalEq,subst_inst2]
  exact rationalEq_refl _

private theorem weighted_rows (c : PTm 2) (A : PTm 3) (I J w x m : PTm n) :
    Γ ⊢[PRAAx] matEq (matSum (weightedRows c A) I (weightedRowsData J w x m) m)
      (matSum (rowTotals (weightedArray c A)) I (totalsData J m (data w x m)) m) m m := by
  apply sum_agrees
  unfold agrees
  ipra_enter [_hi] using [subst_matEq,subst_inst2,subst_weightedRowsData,subst_totalsData,subst_data]
  refine matEq_trans (matEq_of_eq (weightedRows_at c A _ _ _ _ _)) ?_
  refine matEq_trans ?_ (matEq_symm (matEq_of_eq (rowTotals_at _ _ _ _ _)))
  unfold weighted
  apply sum_agrees
  unfold agrees
  ipra_enter [_hj] using [subst_matEq,subst_inst2,subst_data,subst_pairT]
  refine matEq_trans (matEq_of_eq (weighted_at _ _ _ _ _ _)) ?_
  ipra_rw [fst_pair _ _,snd_pair _ _] using [subst_matEq,subst_inst3]
  refine matEq_trans ?_ (matEq_symm (matEq_of_eq (weightedArray_at _ _ _ _ _ _ _)))
  exact scaleMat_congr_matEq (rationalEq_refl _) (matEq_of_eq (row_entry _ _ _ _))

private theorem weighted_column (c : PTm 2) (A : PTm 3) (I j w x m : PTm n) :
    Γ ⊢[PRAAx] matEq (matSum (columnBody (weightedArray c A)) I (pairT j (data w x m)) m)
      (scaleMat (inst2 c j w) (matSum (columnBody A) I (pairT j x) m) m m) m m := by
  apply sum_scaled
  unfold agrees
  ipra_enter [_hi] using [subst_matEq,subst_inst2,subst_data,subst_pairT]
  ipra_rw [fst_pair _ _,snd_pair _ _] using [subst_matEq,subst_inst3]
  refine matEq_trans (matEq_of_eq (weightedArray_at _ _ _ _ _ _ _)) ?_
  refine matEq_trans ?_ (matEq_symm (matEq_of_eq (weighted_at _ _ _ _ _ _)))
  exact scaleMat_congr_matEq (rationalEq_refl _) (matEq_symm (matEq_of_eq (column_entry _ _ _ _)))

theorem avg_weighted (c : PTm 2) (A : PTm 3) (I J w x m : PTm n) :
    Γ ⊢[PRAAx] matEq (matAvg (weightedRows c A) I (weightedRowsData J w x m) m)
      (weighted c (columnAverages A) J w (totalsData I m x) m) m m := by
  unfold matAvg weighted
  refine matEq_trans (scaleMat_congr_matEq (rationalEq_refl _)
    (matEq_trans (weighted_rows c A I J w x m) (matrix_fubini (weightedArray c A) I J m (data w x m)))) ?_
  apply matEq_symm
  apply sum_scaled
  unfold agrees
  ipra_enter [_hj] using [subst_matEq,subst_inst2,subst_data,subst_totalsData,subst_pairT,
    RationalDivision.subst_reciprocal,GaussianRationalSyntheticBounds.subst_natCode]
  ipra_rw [weighted_at c (columnAverages A) _ _ _ _,weighted_at (var 1) (columnTotals (weightedArray c A)) _ _ _ _,
    columnAverages_at A _ _ _ _,columnTotals_at (weightedArray c A) _ _ _ _] using [subst_matEq,subst_scaleMat]
  unfold matAvg
  exact matEq_trans (scaleMat_comm _ _ _ _ _)
    (scaleMat_congr_matEq (rationalEq_refl _) (matEq_symm (weighted_column c A _ _ _ _ _)))

#print axioms weightedRows_at
#print axioms columnAverages_at
#print axioms sum_scaled
#print axioms avg_weighted

end LeanProofs.IPRA.Analysis.RationalMatrixAverages
