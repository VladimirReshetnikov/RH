import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitFrameIdeal

/-! Read a generating column by taking both multipliers
to be the identity. Projection fixes every seed up to the
canonical representation of a Gaussian rational. -/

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
open GaussianScalarColumnSelection (cell_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace RegularFrame

theorem unshifted (p N s i : PTm n) (h : Γ ⊢[PRAAx] field p N)
    (hi : Γ ⊢[PRAAx] lt i (survivors p N s)) :
    let u := groupWord p N s zero
    Γ ⊢[PRAAx] transportIndex p N s u u i ≐ i := by
  intro u
  have a := first_word p N s h
  have w := word_belongs _ _ _ _ h hi
  have l := left_identity _ _ _ _ h.andE₁ h.andE₂.andE₁ w.andE₁
  have r := right_identity _ _ _ _ h.andE₁ h.andE₂.andE₁ w.andE₁
  have e := (change_congr p N s a a (.eqRefl (groupWord p N s i))).eqTrans
    ((product_congr p N s l (.eqRefl _)).eqTrans r)
  exact (rank_congr p N s e).eqTrans (rank_word _ _ _ _ h hi)

theorem seed (p N s A m i j : PTm n) (h : Γ ⊢[PRAAx] field p N)
    (hi : Γ ⊢[PRAAx] lt i (survivors p N s)) (hj : Γ ⊢[PRAAx] lt j m) :
    let G := survivors p N s
    Γ ⊢[PRAAx] cell (orbit p N s A m) i (pack G j zero zero) ≐ recode (cell A i j) := by
  have hz := nonempty p N s h
  exact (packed _ _ _ _ _ _ _ _ _ hi hj hz hz).eqTrans
    (recode_congr (cell_congr (.eqRefl _) (unshifted _ _ _ _ h hi) (.eqRefl _)))

private theorem multiply (x y : PTm n) :
    Γ ⊢[PRAAx] qmul x y ≐ qmul x (recode y) := by
  unfold recode
  ipra_gauss_eq

theorem fixes (p N s A m i j : PTm n) (h : Γ ⊢[PRAAx] field p N)
    (hi : Γ ⊢[PRAAx] lt i (survivors p N s)) (hj : Γ ⊢[PRAAx] lt j m) :
    let G := survivors p N s
    let P := ideal p N s A m
    Γ ⊢[PRAAx] cell (rightMap P A G G m) i j ≐ recode (cell A i j) := by
  intro G P
  have hz := nonempty p N s h
  have hk := pack_lt hj hz hz
  have e := generator _ _ _ _ _ (orbit_shape p N s A m) hi hk
  have c := recode_congr (seed p N s A m i j h hi hj)
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_
    ((right_map_cell P (orbit p N s A m) _ _ _ _ _ hi hk).eqSymm.eqTrans
      (e.eqTrans (c.eqTrans (recode_eq _ (GaussianTranslatedNonconstant.recode_canonical _))))))
  unfold P G
  ipra_qsum_congr [ht] with [h,hj] using [GaussianRationalMatrixFiniteSums.scalarDot,subst_scalarData,
    subst_ideal,subst_field,subst_survivors,subst_orbit,subst_width,subst_pack]
  exact (scalar_body_at _ _ _ _ _).eqTrans (((multiply _ _).eqTrans
    (qmul_congr (.eqRefl _) (seed _ _ _ _ _ _ _ h ht hj).eqSymm)).eqTrans
      (scalar_body_at _ _ _ _ _).eqSymm)

#print axioms unshifted
#print axioms seed
#print axioms fixes

end RegularFrame

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
