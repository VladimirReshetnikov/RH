import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectedRank

/-! # The zero case of rational column rank

The selected projector fixes every original column. Conversely, each
selected column comes from the original matrix, so a zero matrix gives
a zero projector and hence a zero trace. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq_congr rationalLE_congr reflexive subst_rationalEq)
open RationalDivision (rationalEq_trans)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalMatrixAlgebra
open RationalBlockTriangular (zeroMat subst_zeroMat zeroMat_at matMul_zero_left)
open RationalMatrixTraceAndProjectors (metricProjector subst_metricProjector matTrace_zero
  matTrace_congr_matEq)
open RationalOrthogonalBasis (absorbBasis absorbIdxMatch subst_absorbIdxMatch colVec_at
  subst_colVec metricProjector_zero_cols le_of_natCode_le)
open RationalSelectedColumns (selected_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G W m k : PTm n}

private theorem zero_product {A M K : PTm n} (B N : PTm n)
    (h : Γ ⊢[PRAAx] matEq A (zeroMat M K) M K) :
    Γ ⊢[PRAAx] matEq (matMul A B M K N) (zeroMat M N) M N :=
  matEq_trans (matMul_congr_left B M K N h) (matMul_zero_left _ _ _ _)

theorem zero_of_selected_rank (sym : Γ ⊢[PRAAx] symmetric G m)
    (piv : Γ ⊢[PRAAx] positivePivots G m) (e : Γ ⊢[PRAAx] selectedRank G W m k ≐ zero) :
    Γ ⊢[PRAAx] matEq W (zeroMat m k) m k := by
  have h : Γ ⊢[PRAAx] matEq (selectedProjector G W m k) (zeroMat m m) m m := by
    unfold selectedProjector
    ipra_rw [e] using [subst_metricProjector,subst_matEq]
    exact metricProjector_zero_cols _ _ _
  exact matEq_trans (matEq_symm (selected_projector G W m k sym piv).andE₂.andE₂)
    (zero_product W k h)

private theorem selected_zero {B idx r : PTm n}
    (sel : Γ ⊢[PRAAx] absorbIdxMatch B W m zero idx r k)
    (e : Γ ⊢[PRAAx] matEq W (zeroMat m k) m k) :
    Γ ⊢[PRAAx] matEq B (zeroMat m r) m r := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [sel,e] using [subst_absorbIdxMatch,subst_matEq,subst_zeroMat,
    subst_cell,subst_rationalEq]
  have pick := selected_at sel hj
  have eq := pick.andE₂
  ipra_rw [zero_add] at eq using [subst_matEq,subst_colVec]
  have h := matEq_at eq hi (show _ ⊢[PRAAx] lt zero one from le_refl one)
  have left := rationalEq_congr (colVec_at _ _ _ _ hi) (colVec_at _ _ _ _ hi) h
  have right := matEq_at e hi pick.andE₁
  exact rationalEq_congr (.eqRefl _) ((zeroMat_at _ _ _ _ hi pick.andE₁).eqTrans
    (zeroMat_at _ _ _ _ hi hj).eqSymm) (rationalEq_trans left right)

theorem selected_rank_of_zero (sym : Γ ⊢[PRAAx] symmetric G m)
    (piv : Γ ⊢[PRAAx] positivePivots G m) (e : Γ ⊢[PRAAx] matEq W (zeroMat m k) m k) :
    Γ ⊢[PRAAx] selectedRank G W m k ≐ zero := by
  have sel := select_prefix G W m k _ sym piv (le_refl (selectedRank G W m k))
  have h : Γ ⊢[PRAAx] matEq (selectedProjector G W m k) (zeroMat m m) m m :=
    zero_product G m (zero_product _ m (zero_product _ _ (selected_zero sel.andE₂ e)))
  have eq := (selected_projector G W m k sym piv).andE₂.andE₁.eqSymm.eqTrans
    ((matTrace_congr_matEq h).eqTrans (matTrace_zero m))
  exact le_antisymm (le_of_natCode_le (rationalLE_congr eq.eqSymm (.eqRefl _) (reflexive _)))
    (zero_le _)

#print axioms zero_of_selected_rank
#print axioms selected_rank_of_zero

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
