import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadBasisProjection
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianPullbackAdjoint
import IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalWeylCoefficientSplit

/-! Read a square basis from a rectangular table using any fixed
linear map. Agreement is only on field values, so the two blocks
can use different rational encodings. The same agreement preserves
transpose rank, in particular after taking two adjoints. -/

set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRankKernelComparison (rank_le_rank_of_null_inclusion
  null_iff_of_row_dots rowDotsAgree)
open GaussianRationalRankNullityCriterion (rank rank_bound)
open GaussianRationalRightMapComposition (left_map_preserves_null)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalRowElimination (shape rowDot dot_body_at subst_dotData)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_left)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup transpose_shape)
open GaussianTranslatedNonconstant (recode_congr recode_eq recode_canonical subst_recode)
open SpreadNeighborPullAdjoint (double_adjoint_at)
open SpreadOrthogonalProjector (adjoint subst_adjoint)
open TerminalWeylCoefficientSplit (coefficientAgreement agreement_at equalRow subst_coefficientAgreement)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem matching_dots (A B R v x : PTm n) (h : Γ ⊢[PRAAx] coefficientAgreement A B R v) :
    Γ ⊢[PRAAx] rowDotsAgree A B R v x := by
  unfold rowDotsAgree
  ipra_enter [hi] with [h] using [subst_coefficientAgreement]
  unfold rowDot
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] with [h,hi] using [subst_coefficientAgreement,subst_dotData]
  ipra_rw [dot_body_at,dot_body_at,← qmul_recode_left,
    agreement_at _ _ _ _ _ _ h hi hj,qmul_recode_left]

theorem matching_rank (A B R v : PTm n) (ha : Γ ⊢[PRAAx] shape A R v)
    (hb : Γ ⊢[PRAAx] shape B R v) (h : Γ ⊢[PRAAx] coefficientAgreement A B R v) :
    Γ ⊢[PRAAx] rank A R v ≐ rank B R v := by
  refine GaussianRationalRankKernelComparison.rank_eq_of_same_kernel _ _ _ _ _ ha hb ?_
  ipra_enter with [h] using [subst_coefficientAgreement]
  exact null_iff_of_row_dots _ _ _ _ _ (matching_dots _ _ _ _ _ h)

theorem transpose_rank (A B k s : PTm n) (h : Γ ⊢[PRAAx] coefficientAgreement A B k s) :
    Γ ⊢[PRAAx] rank (transpose A k s) s k ≐ rank (transpose B k s) s k := by
  refine matching_rank _ _ _ _ (transpose_shape _ _ _) (transpose_shape _ _ _) ?_
  unfold coefficientAgreement equalRow
  ipra_enter [hi,hj] with [h] using [subst_coefficientAgreement,subst_recode,subst_cell,subst_transpose]
  exact (recode_congr (transpose_lookup _ _ _ _ _ hi hj)).eqTrans
    ((agreement_at _ _ _ _ _ _ h hj hi).eqTrans (recode_congr (transpose_lookup _ _ _ _ _ hi hj)).eqSymm)

theorem double_rank (B k s : PTm n) :
    Γ ⊢[PRAAx] rank (transpose (adjoint (adjoint B k s) s k) k s) s k ≐
      rank (transpose B k s) s k := by
  refine transpose_rank _ _ _ _ ?_
  unfold coefficientAgreement equalRow
  ipra_enter [hi,hj] using [subst_recode,subst_cell,subst_adjoint]
  exact (recode_congr (double_adjoint_at _ _ _ _ _ hi hj)).eqTrans
    (recode_eq _ (recode_canonical _))

theorem rank_of_compression (P Q Y R v : PTm n)
    (hy : Γ ⊢[PRAAx] shape Y R v) (hp : Γ ⊢[PRAAx] shape P v v ⋏ rank P v v ≐ v)
    (h : Γ ⊢[PRAAx] coefficientAgreement P (rightMap Q Y v R v) v v) :
    Γ ⊢[PRAAx] rank Y R v ≐ v := by
  refine le_antisymm (rank_bound _ _ _) (le_congr hp.andE₂ (.eqRefl _)
    (rank_le_rank_of_null_inclusion P Y v R v hp.andE₁ hy ?_))
  ipra_enter [hx] with [h] using [subst_coefficientAgreement,subst_rightMap]
  exact (null_iff_of_row_dots _ _ _ _ _ (matching_dots _ _ _ _ _ h)).iffMpr
    (left_map_preserves_null _ _ _ _ _ _ hx)

#print axioms matching_dots
#print axioms matching_rank
#print axioms transpose_rank
#print axioms double_rank
#print axioms rank_of_compression

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
