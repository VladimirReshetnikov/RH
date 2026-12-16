import IPRADerivations.Analysis.LinearAlgebra.DifferenceTensor.SpreadTensorRank
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPreimageFrame
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRightMapRank

/-! The suffix coordinates in the joint kernel keep their full
dimension after embedding into the ambient ramified representation. -/

set_option autoImplicit false
set_option maxHeartbeats 330000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLiftedFrame

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRowElimination (shape nullRows rowDot)
open GaussianRationalRankNullityCriterion (rank rank_bound zeroVector zero_vector_at subst_zeroVector
  full_count_null_zero zero_nonzero_absurd)
open GaussianRationalRightMapRank (rightMap right_map_shape right_map_null_iff pullback pullback_at)
open GaussianTranslatedNonconstant (recode_eq recode_congr)
open LeanProofs.IPRA.Analysis.SpreadTensorMatrix (matrix shape_matrix subst_matrix)
open SpreadPreimageFrame (frame frame_shape subst_frame)
open SpreadPivotExtension (freeCount subst_freeCount)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem zero_pullback (T N K x : PTm n) (h : Γ ⊢[PRAAx] zeroVector (pullback T N K x) N) :
    Γ ⊢[PRAAx] nullRows T N K x := by
  unfold nullRows
  ipra_enter [hi] with [h] using [subst_zeroVector,GaussianRationalRightMapRank.subst_pullback]
  refine (recode_eq (rowDot _ _ _ _) (GaussianRationalFiniteSum.sum_canonical _ _ _)).eqSymm.eqTrans ?_
  exact (recode_congr (pullback_at _ _ _ _ _ hi)).eqSymm.eqTrans (zero_vector_at _ _ _ h hi)

theorem full_product (A T M N K : PTm n)
    (hA : Γ ⊢[PRAAx] shape A M N) (hT : Γ ⊢[PRAAx] shape T N K)
    (rA : Γ ⊢[PRAAx] rank A M N ≐ N) (rT : Γ ⊢[PRAAx] rank T N K ≐ K) :
    Γ ⊢[PRAAx] rank (rightMap A T M N K) M K ≐ K := by
  refine .orE (lt_or_eq_of_le (rank_bound _ _ _)) ?_ Prf.hyp0
  have bad := GaussianRationalAnnihilatorVector.vector_correct _ _ _
    (.andI (right_map_shape (Γ := Γ) A T M N K).wk Prf.hyp0)
  have pulled := (right_map_null_iff A T M N K _).iffMp bad.andE₂.andE₂
  have h := zero_pullback T N K _ (full_count_null_zero _ _ _ _ hA.wk rA.wk pulled)
  exact .botE _ (zero_nonzero_absurd _ _ (full_count_null_zero _ _ _ _ hT.wk rT.wk h)
    bad.andE₂.andE₁)

def lift (c z f A R M : PTm n) :=
  let s := c*pw z f
  rightMap (matrix c z f) (frame A R M s) (c*pw (succ z) f) s (freeCount A R M s)

ipra_subst lift [GaussianRationalRightMapRank.subst_rightMap]

theorem lifted_shape (c z f A R M : PTm n) :
    Γ ⊢[PRAAx] shape (lift c z f A R M) (c*pw (succ z) f) (freeCount A R M (c*pw z f)) :=
  right_map_shape _ _ _ _ _

theorem full_rank (c z f A R M : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z) :
    Γ ⊢[PRAAx] rank (lift c z f A R M) (c*pw (succ z) f) (freeCount A R M (c*pw z f)) ≐
      freeCount A R M (c*pw z f) :=
  full_product _ _ _ _ _ (shape_matrix c z f) (frame_shape A R M _)
    (LeanProofs.IPRA.Analysis.SpreadTensorMatrix.full_rank c z f hc hz) (SpreadPreimageFrame.full_rank _ _ _ _)

#print axioms full_rank

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLiftedFrame
