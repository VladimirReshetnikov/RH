import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectorSize

/-! The projection onto the old column span fixes every original
combination, even when the old columns are dependent. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectorImage

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_right)
open GaussianRationalRowElimination (shape subst_shape rowDot dot_body_at subst_dotData)
open GaussianRationalRankNullityCriterion (rank subst_rank)
open GaussianRationalRightInverseRank (pullback_right_inverse_at subst_identityCells)
open GaussianRationalRightMapRank (right_map_dot subst_rightMap pullback subst_pullback pullback_at)
open GaussianRationalPivotRowBasis (pivotRows subst_pivotRows)
open SpreadOrthogonalProjector (dual subst_dual projector dual_identity)
open SpreadPivotCoordinates (frame frame_shape frame_rank factor_dot subst_frame)
open SpreadProjectorSize (onto subst_onto)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem full (F M k x i : PTm n)
    (hF : Γ ⊢[PRAAx] shape F M k) (hf : Γ ⊢[PRAAx] rank F M k ≐ k)
    (hi : Γ ⊢[PRAAx] lt i M) :
    Γ ⊢[PRAAx] rowDot (projector F M k) M (pullback F M k x) i ≐ rowDot F k x i := by
  have e := dual_identity F M k hF hf
  refine (right_map_dot F (dual F M k) M k M _ i hi).eqTrans ?_
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [ht] with [e] using [subst_dotData,subst_dual,subst_pullback,subst_identityCells,subst_rightMap]
  have d := pullback_right_inverse_at _ _ _ _ (Syn.shift x) _ e ht
  exact (dot_body_at _ _ _ _).eqTrans ((qmul_congr (.eqRefl _) d).eqTrans
    ((qmul_recode_right _ _).eqTrans (dot_body_at _ _ _ _).eqSymm))

theorem fixed_image (A M N x i : PTm n) (hA : Γ ⊢[PRAAx] shape A M N) (hi : Γ ⊢[PRAAx] lt i M) :
    Γ ⊢[PRAAx] rowDot (onto A M N) M (pullback A M N x) i ≐ rowDot A N x i := by
  let y := pullback (pivotRows A M N) (rank A M N) N x
  refine Prf.eqTrans ?_ ((full (frame A M N) M (rank A M N) y i (frame_shape _ _ _)
    (frame_rank _ _ _ hA) hi).eqTrans (factor_dot A M N x i hA hi))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [ht] with [hA] using [y,subst_dotData,subst_pullback,subst_shape,subst_rank,subst_frame,
    subst_pivotRows,subst_onto,SpreadOrthogonalProjector.subst_projector]
  have e := (pullback_at _ _ (Syn.shift N) (Syn.shift x) _ ht).eqTrans
    ((factor_dot _ _ _ _ _ hA ht).eqSymm.eqTrans (pullback_at _ _ _ _ _ ht).eqSymm)
  exact (dot_body_at _ _ _ _).eqTrans ((qmul_congr (.eqRefl _) e).eqTrans (dot_body_at _ _ _ _).eqSymm)

#print axioms fixed_image

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectorImage
