import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitFrameShift

/-! Every translated column is another column of the same
orbit matrix. The pivot projection therefore fixes it
without any independence assumption on the seeds. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace RegularFrame

private theorem fetch_congr (p N s A G j : PTm n) {i t : PTm n} (e : Γ ⊢[PRAAx] i ≐ t) :
    Γ ⊢[PRAAx] fetch p N s A G i j ≐ fetch p N s A G t j := by
  ipra_rw [e] using [subst_fetch]

theorem moved_cell (f : PTm 2) (p N s A m a b z i j : PTm n) (h : Γ ⊢[PRAAx] field p N)
    (ha : Γ ⊢[PRAAx] belongs p N s a) (hb : Γ ⊢[PRAAx] belongs p N s b)
    (hf : Γ ⊢[PRAAx] realizes f p N s a b z) :
    let G := survivors p N s
    let U := orbit p N s A m
    (Γ ⊢[PRAAx] lt i G) → (Γ ⊢[PRAAx] lt j (width G m)) →
    (Γ ⊢[PRAAx] cell (move f U G (width G m) z) i j ≐ cell U i (shiftColumn p N s a b j)) := by
  intro G U hi hj
  have e := range_at _ _ _ _ (in_range _ _ _ _ _ _ _ h ha hb hf) hi
  have l := labels _ _ _ _ _ _ _ h ha hb hj
  have pos := Common.pos_of_one_le (nonempty p N s h)
  refine (move_at _ _ _ _ _ _ _ hi hj).eqTrans
    ((orbit_at _ _ _ _ _ _ _ e hj).eqTrans (Prf.eqTrans ?_
      (packed _ _ _ _ _ _ _ _ _ hi l.andE₁ l.andE₂.andE₁ l.andE₂.andE₂).eqSymm))
  refine (fetch_congr p N s A G j (run _ _ _ _ _ _ _ _ hf)).eqTrans ?_
  exact shifted_term _ _ _ _ _ _ _ _ _ _ h ha hb hi (div_mod_at pos).andE₂ (div_mod_at pos).andE₂

theorem shifted_columns (f : PTm 2) (p N s A m a b z j : PTm n) (h : Γ ⊢[PRAAx] field p N)
    (ha : Γ ⊢[PRAAx] belongs p N s a) (hb : Γ ⊢[PRAAx] belongs p N s b)
    (hf : Γ ⊢[PRAAx] realizes f p N s a b z) :
    let G := survivors p N s
    let U := orbit p N s A m
    (Γ ⊢[PRAAx] lt j (width G m)) →
    (Γ ⊢[PRAAx] equalColumns (move f U G (width G m) z) U G j (shiftColumn p N s a b j)) := by
  intro G U hj
  unfold G at hj
  dsimp only [equalColumns,G,U]
  ipra_enter [hi] with [h,ha,hb,hf,hj] using [subst_field,subst_belongs,subst_realizes,
    subst_width,subst_survivors,subst_orbit,subst_move,subst_shiftColumn]
  exact moved_cell _ _ _ _ _ _ _ _ _ _ _ h ha hb hf hi hj

theorem fixed_column (f : PTm 2) (p N s A m a b z i j : PTm n) (h : Γ ⊢[PRAAx] field p N)
    (ha : Γ ⊢[PRAAx] belongs p N s a) (hb : Γ ⊢[PRAAx] belongs p N s b)
    (hf : Γ ⊢[PRAAx] realizes f p N s a b z) :
    let G := survivors p N s
    let L := width G m
    let U := orbit p N s A m
    let V := move f U G L z
    (Γ ⊢[PRAAx] lt i G) → (Γ ⊢[PRAAx] lt j L) →
    (Γ ⊢[PRAAx] cell (rightMap (onto U G L) V G G L) i j ≐ cell V i j) := by
  intro G L U V hi hj
  have l := labels _ _ _ _ _ _ _ h ha hb hj
  have hk : Γ ⊢[PRAAx] lt (shiftColumn p N s a b j) L := pack_lt l.andE₁ l.andE₂.andE₁ l.andE₂.andE₂
  refine matched_generator U V G L i j _ (orbit_shape _ _ _ _ _) hi hj hk
    (shifted_columns _ _ _ _ _ _ _ _ _ _ h ha hb hf hj) ?_
  exact canonical_congr (orbit_at _ _ _ _ _ _ _ hi hk) (GaussianTranslatedNonconstant.recode_canonical _)

#print axioms shifted_columns
#print axioms fixed_column

end RegularFrame

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
