import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitFrameShift

/-! The chosen enumeration starts with the identity. Its
translate is the translating index, while every conjugation
leaves it fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowElimination (shape subst_shape)
open GaussianRationalRankNullityCriterion (rank subst_rank)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPermutationSum (range_at inverse_at)
open SpreadOrthogonalProjector (projector subst_projector adjoint subst_adjoint adjoint_at dual subst_dual)
open SpreadMatrixTrace (same subst_same row subst_row read chain flip post pre assoc star reverse_product)
open SpreadProjectionPairing (orthogonal of_frame)
open SpreadProjectorSize (onto subst_onto)
open SpreadPivotCoordinates (frame frame_shape frame_rank subst_frame)
open GaussianTranslatedNonconstant (recode subst_recode recode_eq recode_congr)
open GaussianRationalHorner (canonical canonical_congr qmul)
open SpreadSingular (field subst_field belongs subst_belongs survivors subst_survivors
  groupWord subst_groupWord groupRank subst_groupRank product subst_product identity subst_identity
  reciprocal subst_reciprocal transportIndex subst_transportIndex transport_combine word_rank rank_word
  first_word word_belongs unit_belongs inverse_belongs product_belongs nonempty change_congr rank_congr
  left_identity right_identity right_inverse left_inverse)
open SpreadSingular (product_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace RegularFrame

theorem translate_zero (p N s g : PTm n) (h : Γ ⊢[PRAAx] field p N)
    (hg : Γ ⊢[PRAAx] lt g (survivors p N s)) :
    let z := SpreadClassMass.key g zero (parameters p N s) zero
    Γ ⊢[PRAAx] inst2 translate zero z ≐ g := by
  intro z
  have e := run _ _ _ _ _ _ _ zero (translate_program (Γ := Γ) p N s g zero zero)
  have a := first_word p N s h
  have b := unit_belongs p N s h
  have c := word_belongs p N s g h hg
  have u := left_identity p N s (identity p N s) h.andE₁ h.andE₂.andE₁ b.andE₁
  have l := (product_congr p N s (.eqRefl _) a).eqTrans u
  have r := (product_congr p N s l (.eqRefl _)).eqTrans
    (left_identity _ _ _ _ h.andE₁ h.andE₂.andE₁ c.andE₁)
  exact e.eqTrans ((rank_congr _ _ _ r).eqTrans (rank_word _ _ _ _ h hg))

theorem conjugate_zero (p N s g y : PTm n) (h : Γ ⊢[PRAAx] field p N)
    (hg : Γ ⊢[PRAAx] lt g (survivors p N s)) :
    Γ ⊢[PRAAx] inst2 conjugate zero (pairT g (pairT (parameters p N s) y)) ≐ zero := by
  have e := run _ _ _ _ _ _ _ zero (conjugate_program (Γ := Γ) p N s g y)
  have a := first_word p N s h
  have c := word_belongs p N s g h hg
  have l := (product_congr p N s (.eqRefl _) a).eqTrans
    (right_identity _ _ _ _ h.andE₁ h.andE₂.andE₁ c.andE₁)
  have r := (product_congr p N s l (.eqRefl _)).eqTrans
    ((right_inverse _ _ _ _ h.andE₁ h.andE₂.andE₁ c.andE₂).eqTrans a.eqSymm)
  exact e.eqTrans ((rank_congr _ _ _ r).eqTrans (rank_word _ _ _ _ h (nonempty _ _ _ h)))

#print axioms translate_zero
#print axioms conjugate_zero

end RegularFrame

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
