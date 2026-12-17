import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOmittedWeights

/-! # Move a row test inside a weighted matrix sum

The input matrices need only agree entrywise with their proposed
weighted sums. Apply the test to the weights to obtain a representation
of the omitted rows with the same samples and dimensions. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalGreedySubspaceSelection (matSum subst_matSum)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B D W F G : PTm 2} {I J k x z m : PTm n}

def sumAt (W G : PTm 2) (k J m z x : PTm n) :=
  matSum (GaussianRationalFubini.rowBody (distributed W G)) J (pairT k (weightsData m z x)) m

ipra_subst sumAt [subst_matSum,subst_weightsData]

theorem omitted_row_hit (W G : PTm 2) (J m x : PTm n)
    (hit : Γ ⊢[PRAAx] inst2 A k z ≐ inst2 B k z) :
    Γ ⊢[PRAAx] matEq (sumAt (omitWeights A B W) G k J m z x) (zeroMat m m) m m := by
  apply sum_vanishes
  unfold vanishes
  ipra_enter [_hi] with [hit] using [subst_inst2,subst_weightsData,subst_matEq,subst_zeroMat]
  simpa only [contributionAt,GaussianRationalFubini.row_body_at,Syn.shift] using
    (omitted_hit W G (var 0) (Syn.shift m) (Syn.shift x) hit)

theorem omitted_row_miss (W G : PTm 2) (J m x : PTm n)
    (miss : Γ ⊢[PRAAx] neg (inst2 A k z ≐ inst2 B k z)) :
    Γ ⊢[PRAAx] matEq (sumAt (omitWeights A B W) G k J m z x) (sumAt W G k J m z x) m m := by
  apply sum_agrees
  unfold agrees
  ipra_enter [_hi] with [miss] using [neg,subst_inst2,subst_weightsData,subst_matEq]
  apply matEq_of_eq
  simpa only [contributionAt,GaussianRationalFubini.row_body_at,Syn.shift] using
    (omitted_miss W G (var 0) (Syn.shift m) (Syn.shift x) miss)

theorem omitted_row (A B : PTm 2) (width : Γ ⊢[PRAAx] inst2 D k z ≐ m)
    (row : Γ ⊢[PRAAx] matEq (inst2 F k z)
      (inst2 (rowTotals (distributed W G)) k (totalsData J m (weightsData m z x))) m m) :
    Γ ⊢[PRAAx] matEq (inst2 (omitAt A B D F) k z)
      (inst2 (rowTotals (distributed (omitWeights A B W) G)) k (totalsData J m (weightsData m z x))) m m := by
  refine matEq_trans ?_ (matEq_symm (matEq_of_eq (rowTotals_at (distributed (omitWeights A B W) G) k J m (weightsData m z x))))
  have raw := matEq_trans row (matEq_of_eq (rowTotals_at (distributed W G) k J m (weightsData m z x)))
  simp only [inst2,subst_omitAt]
  ipra_rcases eq_or_ne (inst2 A k z) (inst2 B k z) as hit | miss with [width,raw]
  · have e : (inst2 A k z ≐ inst2 B k z) :: Γ ⊢[PRAAx] zeroMat (inst2 D k z) (inst2 D k z) ≐ zeroMat m m := by
      ipra_rw [width] using [subst_zeroMat]
    exact matEq_trans (matEq_of_eq ((condVal_one (eqb_of_eq hit)).eqTrans e))
      (matEq_symm (omitted_row_hit W G J m x hit))
  exact matEq_trans (matEq_of_eq (condVal_zero (eqb_of_ne miss)))
    (matEq_trans raw (matEq_symm (omitted_row_miss W G J m x miss)))

theorem omitted_rows (A B : PTm 2) (width : Γ ⊢[PRAAx] widths D I z m)
    (rows : Γ ⊢[PRAAx] agrees F (rowTotals (distributed W G)) I z (totalsData J m (weightsData m z x)) m) :
    Γ ⊢[PRAAx] agrees (omitAt A B D F) (rowTotals (distributed (omitWeights A B W) G)) I z
      (totalsData J m (weightsData m z x)) m := by
  have size := width.allOpen
  have allRows := rows.allOpen
  unfold agrees
  ipra_enter [hk] using [subst_matEq,subst_inst2,subst_totalsData,subst_weightsData]
  simp only [Syn.shift,subst_totalsData,subst_weightsData] at allRows
  exact omitted_row A B (size.wk.impE hk) (allRows.wk.impE hk)

#print axioms omitted_row_hit
#print axioms omitted_row_miss
#print axioms omitted_rows

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
