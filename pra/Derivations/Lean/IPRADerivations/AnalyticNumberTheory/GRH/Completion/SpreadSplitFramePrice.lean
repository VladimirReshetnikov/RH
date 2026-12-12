import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitFrameDiagonal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadClassBound

/-! Express the scaled first entry test as an integer
bound on the dimension of the generated ideal. -/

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
open GaussianRationalNaturalScale (naturalPoint natural_point_mul natScale_as_product)
open GaussianRationalHorner (qmul_canonical)
open GaussianRationalRiemannRefinement (weight)
open GaussianRationalMetric (qsub)
open GaussianPositiveRealArithmetic (positive positive_congr)
open TwistThetaFejerWeightedErrors (scaled_constant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace RegularFrame

private theorem interchange (a g x : PTm n) :
    Γ ⊢[PRAAx] qmul a (qmul g x) ≐ qmul g (qmul a x) := by ipra_gauss_eq

private theorem cancel (G a x : PTm n) (hg : Γ ⊢[PRAAx] le one G) :
    Γ ⊢[PRAAx] qmul (weight one one G) (qmul a (qmul (naturalPoint G) x)) ≐ qmul a x :=
  (qmul_congr (.eqRefl _) ((interchange _ _ _).eqTrans
    (natScale_as_product G (qmul a x)).eqSymm)).eqTrans
      (scaled_constant _ _ hg (qmul_canonical _ _))

theorem price (p N s A m K : PTm n) (h : Γ ⊢[PRAAx] field p N)
    (cap : Γ ⊢[PRAAx] le (K*K*size p N s A m) (survivors p N s*two)) :
    let P := ideal p N s A m
    Γ ⊢[PRAAx] positive (qsub (naturalPoint two) (qmul (naturalPoint (K*K)) (cell P zero zero))) := by
  intro P
  have hg := nonempty p N s h
  have cost := SpreadClassMass.normalize _ _ _ hg (SpreadGramError.natural_order _ _ cap)
  have e := (natural_point_mul (Γ := Γ) (K*K) (size p N s A m)).eqSymm.eqTrans
    (qmul_congr (.eqRefl _) (identity_mass _ _ _ _ _ h).eqSymm)
  exact positive_congr (SpreadGramError.sub_congr (.eqRefl _)
    ((qmul_congr (.eqRefl _) e).eqTrans (cancel _ _ _ hg))) cost

#print axioms price

end RegularFrame

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
