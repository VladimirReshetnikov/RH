import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisChoice

/-! Select the square pivot basis in a full row rank matrix to
prove that its columns span. Apply this to a family projected
onto the target space. -/

set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalFullRowInverse (inverse inverse_identity)
open GaussianRationalRankKernelComparison (rank_le_rank_of_null_inclusion)
open GaussianRationalRankNullityCriterion (rank subst_rank rank_bound)
open GaussianRationalRankRowBound (rank_le_rows)
open GaussianRationalRightMapRank (rightMap right_map_shape rank_right_map_le)
open GaussianRationalRowElimination (shape rowDot null_at subst_dotData dot_body_at)
open GaussianRationalRowIndependence (transpose transpose_lookup transpose_shape subst_transpose)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalTransposeRank (identity_rank)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (A v m : PTm n)

theorem chosen_dot (x j : PTm n) (h : Γ ⊢[PRAAx] rank A v m ≐ v) (hj : Γ ⊢[PRAAx] lt j v) :
    Γ ⊢[PRAAx] rowDot (transpose (chosen A v m) v v) v x j ≐
      rowDot (transpose A v m) v x (index A v m j) := by
  unfold rowDot
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [h,hj] using [subst_dotData,subst_transpose,subst_chosen,subst_index,subst_rank]
  have pick := lt_congr (.eqRefl _) h.eqSymm hj
  have e := (transpose_lookup _ _ _ _ _ hj hi).eqTrans
    ((original _ _ _ _ _ hi pick).eqTrans
      (transpose_lookup _ _ _ _ _ (pivot_bounds _ _ _ _ pick) hi).eqSymm)
  exact (dot_body_at _ _ _ _).eqTrans ((qmul_congr e (.eqRefl _)).eqTrans
    (dot_body_at _ _ _ _).eqSymm)

theorem spanning_of_rank (ha : Γ ⊢[PRAAx] shape A v m) (h : Γ ⊢[PRAAx] rank A v m ≐ v) :
    Γ ⊢[PRAAx] rank (transpose A v m) m v ≐ v := by
  have b := basis A v m ha v h
  have tr := GaussianRationalTransposeRank.full _ _ b.andE₁ b.andE₂
  refine le_antisymm (rank_bound _ _ _) (le_congr tr (.eqRefl _)
    (rank_le_rank_of_null_inclusion _ _ _ _ _ (transpose_shape _ _ _) (transpose_shape _ _ _) ?_))
  ipra_enter [hx] with [h] using [subst_transpose,subst_chosen,subst_rank]
  ipra_enter [hj] with [hx,h] using [subst_transpose,subst_chosen,subst_rank,
    GaussianRationalRowElimination.subst_nullRows]
  have pick := lt_congr (.eqRefl _) h.eqSymm hj
  exact (chosen_dot _ _ _ _ _ h hj).eqTrans (null_at _ _ _ _ _ hx (pivot_bounds _ _ _ _ pick))

theorem projected (B s : PTm n) (ha : Γ ⊢[PRAAx] shape A v m)
    (hp : Γ ⊢[PRAAx] rank A v m ≐ v)
    (h : Γ ⊢[PRAAx] rank (transpose B m s) s m ≐ m) :
    Γ ⊢[PRAAx] rank (transpose (rightMap A B v m s) v s) s v ≐ v :=
  spanning_of_rank _ _ _ (right_map_shape _ _ _ _ _)
    ((GaussianRationalRightInverseRank.rank_right_map_eq_of_right_inverse
      A B (inverse B m s) v m s ha (inverse_identity B m s h)).eqTrans hp)

#print axioms chosen_dot
#print axioms spanning_of_rank
#print axioms projected

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
