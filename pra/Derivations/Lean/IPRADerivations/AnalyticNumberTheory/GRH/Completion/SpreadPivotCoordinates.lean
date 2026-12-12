import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadVectorDifference
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianPivotTransposeCoordinates
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalFullRowInverse
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRankKernelComparison

/-! A Gaussian matrix factors through exactly its computed rank.
The pivot rows C have a right inverse J. Since the original matrix A
and C have identical kernels, (A J) C acts like A on every vector.
Thus the columns of A J give a full-rank frame for the column space. -/

set_option autoImplicit false
set_option maxHeartbeats 340000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPivotCoordinates

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRowElimination (shape subst_shape rowDot nullRows null_at subst_nullRows)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_shape)
open GaussianRationalPivotRowBasis (pivotRows subst_pivotRows)
open GaussianRationalRankNullityCriterion (rank rank_bound subst_rank zeroVector zero_nonzero_absurd)
open GaussianRationalRightMapRank (rightMap right_map_shape subst_rightMap pullback subst_pullback
  pullback_at right_map_dot rank_right_map_le)
open GaussianRationalRightInverseRank (identityCells subst_identityCells pullback_right_inverse_at)
open GaussianRationalFullRowInverse (inverse subst_inverse inverse_identity)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalSyntheticDivision (qsub_congr)
open GaussianTranslatedNonconstant (recode_congr recode_eq)
open GaussianCoefficientNormOrder (qsub_self)
open TerminalPivotTransposeCoordinates (pivotColumn pivot_column_live pivot_transpose_dot)
open SpreadVectorDifference (difference subst_difference from_pivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem coordinate_kernel (A M N x : PTm n) (hA : Γ ⊢[PRAAx] shape A M N)
    (h : Γ ⊢[PRAAx] nullRows (transpose (pivotRows A M N) (rank A M N) N) N (rank A M N) x) :
    Γ ⊢[PRAAx] zeroVector x (rank A M N) := by
  unfold zeroVector
  ipra_enter [hi] with [hA,h] using [subst_shape,subst_rank,subst_transpose,subst_pivotRows,subst_nullRows]
  exact (pivot_transpose_dot _ _ _ _ _ hA hi).eqSymm.eqTrans
    (null_at _ _ _ _ _ h (pivot_column_live _ _ _ _ hi))

theorem coordinate_rank (A M N : PTm n) (hA : Γ ⊢[PRAAx] shape A M N) :
    let k := rank A M N
    Γ ⊢[PRAAx] rank (transpose (pivotRows A M N) k N) N k ≐ k := by
  intro k
  refine .orE (lt_or_eq_of_le (rank_bound _ _ _)) ?_ Prf.hyp0
  have bad := GaussianRationalAnnihilatorVector.vector_correct _ _ _
    (.andI (transpose_shape (Γ := Γ) (pivotRows A M N) k N).wk Prf.hyp0)
  exact .botE _ (zero_nonzero_absurd _ _ (coordinate_kernel A M N _ hA.wk bad.andE₂.andE₂)
    bad.andE₂.andE₁)

theorem replace (C J k N x : PTm n)
    (h : Γ ⊢[PRAAx] identityCells (rightMap C J k N k) k) :
    Γ ⊢[PRAAx] nullRows C k N (difference N (pullback J N k (pullback C k N x)) x) := by
  unfold nullRows
  ipra_enter [hi] with [h] using [subst_identityCells,subst_rightMap,subst_difference,subst_pullback]
  have e := (pullback_at (Syn.shift C) _ (Syn.shift N) (Syn.shift x) _ hi)
  have back := (pullback_at _ _ _ _ _ hi).eqSymm.eqTrans
    ((pullback_right_inverse_at _ _ _ _ (pullback (Syn.shift C) _ (Syn.shift N) (Syn.shift x)) _ h hi).eqTrans
      ((recode_congr e).eqTrans (recode_eq _ (sum_canonical _ _ _))))
  exact (SpreadVectorDifference.dot _ _ _ _ _ _ (le_refl _)).eqTrans
    ((qsub_congr back (.eqRefl _)).eqTrans (qsub_self _))

def frame (A M N : PTm n) :=
  let k := rank A M N
  rightMap A (inverse (pivotRows A M N) k N) M N k

ipra_subst frame

theorem frame_shape (A M N : PTm n) : Γ ⊢[PRAAx] shape (frame A M N) M (rank A M N) :=
  right_map_shape _ _ _ _ _

theorem factor_dot (A M N x i : PTm n) (hA : Γ ⊢[PRAAx] shape A M N) (hi : Γ ⊢[PRAAx] lt i M) :
    Γ ⊢[PRAAx] rowDot (frame A M N) (rank A M N) (pullback (pivotRows A M N) (rank A M N) N x) i ≐
      rowDot A N x i := by
  let C := pivotRows A M N
  let k := rank A M N
  have e := inverse_identity C k N (coordinate_rank A M N hA)
  exact (right_map_dot A (inverse C k N) M N k _ i hi).eqTrans
    (from_pivots _ _ _ _ _ _ hA hi (replace C _ k N x e))

theorem frame_rank (A M N : PTm n) (hA : Γ ⊢[PRAAx] shape A M N) :
    Γ ⊢[PRAAx] rank (frame A M N) M (rank A M N) ≐ rank A M N := by
  let C := pivotRows A M N
  let F := frame A M N
  let k := rank A M N
  refine le_antisymm (rank_bound _ _ _) (le_trans ?_ (rank_right_map_le F C M k N (frame_shape A M N)))
  refine GaussianRationalRankKernelComparison.rank_le_rank_of_null_inclusion A _ M M N hA
    (right_map_shape _ _ _ _ _) ?_
  ipra_enter [h,hi] with [hA] using [C,F,k,subst_shape,subst_frame,subst_pivotRows,subst_rank,
    subst_rightMap,subst_nullRows]
  exact (factor_dot _ _ _ _ _ hA hi).eqSymm.eqTrans
    ((right_map_dot _ _ _ _ _ _ _ hi).eqSymm.eqTrans (null_at _ _ _ _ _ h hi))

#print axioms factor_dot
#print axioms frame_rank

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPivotCoordinates
