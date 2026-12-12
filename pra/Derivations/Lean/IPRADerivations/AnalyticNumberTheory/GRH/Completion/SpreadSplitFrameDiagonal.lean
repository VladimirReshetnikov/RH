import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitFrameIdeal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitFrameOrigin

/-! Translation invariance makes the diagonal constant.
Its sum is the exact rank, even for redundant seeds. -/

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
open GaussianScalarColumnSelection (cell_congr)
open GaussianRationalNaturalScale (naturalPoint natScale_as_product)
open GaussianRationalRiemannRefinement (constantBody constant_sum)
open SpreadMatrixTrace (tr diagonal_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace RegularFrame

theorem diagonal (p N s A m i : PTm n) (h : Γ ⊢[PRAAx] field p N)
    (hi : Γ ⊢[PRAAx] lt i (survivors p N s)) :
    let P := ideal p N s A m
    Γ ⊢[PRAAx] cell P i i ≐ cell P zero zero := by
  intro P
  have a := word_belongs _ _ _ _ h hi
  have b := inverse_belongs _ _ _ _ h a
  have u := unit_belongs _ _ s h
  have hz := nonempty p N s h
  have e := translate_zero _ _ _ _ h hi
  exact (cell_congr (.eqRefl P) e.eqSymm e.eqSymm).eqTrans
    (ideal_invariant translate reverseTranslate p N s A m _ _ _ _ _ zero zero h u a u b
      (translate_program p N s i zero zero) (undo_program p N s i zero zero)
      (translation_perm _ _ _ _ _ _ h hi) hz hz)

theorem identity_mass (p N s A m : PTm n) (h : Γ ⊢[PRAAx] field p N) :
    let P := ideal p N s A m
    let G := survivors p N s
    Γ ⊢[PRAAx] qmul (naturalPoint G) (cell P zero zero) ≐ naturalPoint (size p N s A m) := by
  intro P G
  have e : Γ ⊢[PRAAx] tr P G ≐ GaussianRationalFiniteSum.sum constantBody G (cell P zero zero) := by
    unfold P G
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hi] with [h] using [subst_ideal,subst_field,subst_survivors,subst_cell]
    rw [diagonal_at]
    exact diagonal _ _ _ _ _ _ h hi
  exact (e.eqTrans ((constant_sum _ _).eqTrans (natScale_as_product _ _))).eqSymm.eqTrans
    (ideal_trace p N s A m)

#print axioms diagonal
#print axioms identity_mass

end RegularFrame

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
