import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisAppend
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalFullRowInverse
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalTransposeRank

/-! If the auxiliary family spans, appending it gives full row
rank. A vector annihilated by the transpose is already annihilated
on the last block. A computed right inverse then certifies the rank. -/

set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalFullRowInverse (inverse inverse_identity)
open GaussianRationalRankKernelComparison (rank_le_rank_of_null_inclusion)
open GaussianRationalRankNullityCriterion (rank rank_bound)
open GaussianRationalRankRowBound (rank_le_rows)
open GaussianRationalRightMapRank (rightMap right_map_shape rank_right_map_le)
open GaussianRationalRowElimination (shape rowDot null_at subst_dotData dot_body_at)
open GaussianRationalRowIndependence (transpose transpose_lookup transpose_shape subst_transpose)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalTransposeRank (identity_rank)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (A B v m s : PTm n)

private theorem offset {a b : PTm n} (w : PTm n) (h : Γ ⊢[PRAAx] lt a b) :
    Γ ⊢[PRAAx] lt (w+a) (w+b) := by ipra_le sl h

theorem suffix_dot (x j : PTm n) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] rowDot (transpose B v s) v x j ≐
      rowDot (transpose (combined A B v m s) v (m+s)) v x (m+j) := by
  unfold rowDot
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [hj] using [subst_dotData,subst_transpose,subst_combined]
  ipra_scope i sh Δ
  have e := (transpose_lookup (sh B) _ _ _ _ hj hi).eqTrans
    ((second_at (sh A) _ _ (sh m) _ _ _ hi hj).eqSymm.eqTrans
      (transpose_lookup _ _ _ _ _ (offset (sh m) hj) hi).eqSymm)
  exact (dot_body_at _ _ _ _).eqTrans ((qmul_congr e (.eqRefl _)).eqTrans
    (dot_body_at _ _ _ _).eqSymm)

theorem spans (h : Γ ⊢[PRAAx] rank (transpose B v s) s v ≐ v) :
    Γ ⊢[PRAAx] rank (transpose (combined A B v m s) v (m+s)) (m+s) v ≐ v := by
  refine le_antisymm (rank_bound _ _ _) (le_congr h (.eqRefl _)
    (rank_le_rank_of_null_inclusion _ _ _ _ _ (transpose_shape _ _ _) (transpose_shape _ _ _) ?_))
  ipra_enter [hx] using [subst_combined,subst_transpose]
  ipra_enter [hj] with [hx] using [subst_combined,subst_transpose,GaussianRationalRowElimination.subst_nullRows]
  exact (suffix_dot _ _ _ _ _ _ _ hj).eqTrans (null_at _ _ _ _ _ hx (by ipra_le sl hj))

theorem full_row_rank (hA : Γ ⊢[PRAAx] shape A v m)
    (h : Γ ⊢[PRAAx] rank (transpose A v m) m v ≐ v) :
    Γ ⊢[PRAAx] rank A v m ≐ v := by
  have id := identity_rank (rightMap A (inverse A v m) v m v) v (right_map_shape _ _ _ _ _)
    (inverse_identity A v m h)
  exact le_antisymm (rank_le_rows _ _ _) (le_congr id (.eqRefl _)
    (rank_right_map_le A (inverse A v m) v m v hA))

theorem combined_rank (h : Γ ⊢[PRAAx] rank (transpose B v s) s v ≐ v) :
    Γ ⊢[PRAAx] rank (combined A B v m s) v (m+s) ≐ v :=
  full_row_rank _ _ _ (combined_shape _ _ _ _ _) (spans A B v m s h)

#print axioms suffix_dot
#print axioms spans
#print axioms full_row_rank
#print axioms combined_rank

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
