import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitFrameIdeal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitFrameOrigin
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLift

/-! The computed projector supplies a class function.
Apply conjugation to both indices and fix the identity. -/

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
open SpreadClassPairing (coeff coeff_at fixed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace RegularFrame

theorem first_row (p N s A m g y i : PTm n) (h : Γ ⊢[PRAAx] field p N)
    (hg : Γ ⊢[PRAAx] lt g (survivors p N s)) (hi : Γ ⊢[PRAAx] lt i (survivors p N s)) :
    let P := ideal p N s A m
    let z := pairT g (pairT (parameters p N s) y)
    Γ ⊢[PRAAx] cell P zero (inst2 conjugate i z) ≐ cell P zero i := by
  intro P z
  have a := word_belongs _ _ _ _ h hg
  have b := inverse_belongs _ _ _ _ h a
  exact (cell_congr (.eqRefl P) (conjugate_zero p N s g y h hg).eqSymm (.eqRefl _)).eqTrans
    (ideal_invariant conjugate reverseConjugate p N s A m _ _ _ _ z zero i h a b b a
      (conjugate_program p N s g y) (reverse_program p N s g y)
      (conjugation_perm p N s g y h hg) (nonempty _ _ _ h) hi)

theorem coefficient_at (p N s A m K g d u i : PTm n) (h : Γ ⊢[PRAAx] field p N)
    (hg : Γ ⊢[PRAAx] lt g (survivors p N s)) (hi : Γ ⊢[PRAAx] lt i (survivors p N s)) :
    let x := pairT K (ideal p N s A m)
    let y := pairT d (input p N s u)
    Γ ⊢[PRAAx] inst2 coeff (inst2 (forLevel conjugate) i (pairT g (pairT x y))) x ≐ inst2 coeff i x := by
  intro x y
  have r := level_at (Γ := Γ) conjugate p N s g i x d u
  have c := (cell_congr (.eqRefl (ideal p N s A m)) (.eqRefl zero) r).eqTrans
    (first_row _ _ _ _ _ _ y _ h hg hi)
  exact (coeff_at _ _ _).eqTrans ((qmul_congr (.eqRefl _) c).eqTrans (coeff_at _ _ _).eqSymm)

theorem central (p N s A m K d u : PTm n) (h : Γ ⊢[PRAAx] field p N) :
    let G := survivors p N s
    let x := pairT K (ideal p N s A m)
    let y := pairT d (input p N s u)
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift G) ⟶
      fixed coeff (forLevel conjugate) (Syn.shift G) (var 0) (Syn.shift x) (Syn.shift y)) := by
  dsimp only [fixed]
  ipra_enter [hg,hi] with [h] using [subst_field,subst_survivors,subst_ideal,subst_input]
  exact coefficient_at _ _ _ _ _ _ _ _ _ _ h hg hi

#print axioms first_row
#print axioms coefficient_at
#print axioms central

end RegularFrame

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
