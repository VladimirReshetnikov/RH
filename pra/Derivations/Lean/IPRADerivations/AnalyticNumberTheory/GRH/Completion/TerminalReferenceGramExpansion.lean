import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalReferenceGramLiteral

/-! Pass the left inverse of the coefficient expansion to the
literal rational filling table produced by the integral witness. -/

set_option autoImplicit false
set_option maxHeartbeats 430000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRankKernelComparison (rank_le_rank_of_null_inclusion rank_eq_of_same_kernel
  null_iff_of_row_dots rowDotsAgree)
open GaussianRationalRankNullityCriterion (rank rank_bound)
open GaussianRationalRightInverseRank (identityCells)
open GaussianRationalRightMapComposition (left_map_preserves_null)
open GaussianRationalRightMapRank (rightMap right_map_shape subst_rightMap)
open GaussianRationalRowElimination (shape rowDot dot_body_at subst_dotData)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalTransposeRank (identity_rank)
open RationalRowSpanGaussianEmbedding (matrix matrix_shape subst_matrix)
open TerminalIntegralCoefficientCertificate (certificateBit subst_certificateBit certificate_coordinate certificate_rank)
open TerminalWeylCoefficientSplit (fillingCoordinates subst_fillingCoordinates coefficientAgreement coefficient_split)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem rank_of_left (A S b N : PTm n) (s : Γ ⊢[PRAAx] shape A b N)
    (h : Γ ⊢[PRAAx] identityCells (rightMap S A N b N) N) :
    Γ ⊢[PRAAx] rank A b N ≐ N := by
  have u := right_map_shape (Γ := Γ) S A N b N
  refine le_antisymm (rank_bound A b N)
    (le_congr (identity_rank _ _ u h) (.eqRefl _) (rank_le_rank_of_null_inclusion _ _ _ _ _ u s ?_))
  ipra_enter [v] using [subst_rightMap]
  exact left_map_preserves_null _ _ _ _ _ _ v

theorem literal_dots (U Z M B b N L v : PTm n)
    (h : Γ ⊢[PRAAx] certificateBit U Z M B b N L ≐ one) :
    Γ ⊢[PRAAx] rowDotsAgree (matrix (literal Z b N) b N) (fillingCoordinates M B b N L) b N v := by
  unfold rowDotsAgree
  ipra_enter [hi] with [h] using [subst_certificateBit,subst_matrix,subst_literal,subst_fillingCoordinates]
  unfold rowDot
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] with [h,hi] using
    [subst_certificateBit,subst_matrix,subst_literal,subst_fillingCoordinates,subst_dotData]
  have a := certificate_coordinate _ _ _ _ _ _ _ _ _ h hi hj
  have e := (literal_at _ _ _ _ _ hi hj).eqTrans a.eqSymm
  exact (dot_body_at _ _ _ _).eqTrans ((qmul_congr e (.eqRefl _)).eqTrans (dot_body_at _ _ _ _).eqSymm)

theorem expanded_rank (U Z S M B b N L : PTm n)
    (h : Γ ⊢[PRAAx] certificateBit U Z M B b N L ≐ one)
    (rev : Γ ⊢[PRAAx] coefficientAgreement (rightMap S M N b L) B N L) :
    Γ ⊢[PRAAx] rank (matrix (literal Z b N) b N) b N ≐ N := by
  have left := coefficient_split S M B b N L (certificate_rank _ _ _ _ _ _ _ h) rev
  have s := right_map_shape (Γ := Γ) M (GaussianRationalFullRowInverse.inverse B N L) b L N
  refine Prf.eqTrans (t := rank (fillingCoordinates M B b N L) b N)
    (rank_eq_of_same_kernel _ _ _ _ _ (matrix_shape _ _ _) s ?_)
    (rank_of_left _ _ _ _ s left)
  ipra_enter with [h] using [subst_certificateBit,subst_literal,subst_matrix,subst_fillingCoordinates]
  exact null_iff_of_row_dots _ _ _ _ _ (literal_dots _ _ _ _ _ _ _ _ h)

#print axioms rank_of_left
#print axioms literal_dots
#print axioms expanded_rank

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram
