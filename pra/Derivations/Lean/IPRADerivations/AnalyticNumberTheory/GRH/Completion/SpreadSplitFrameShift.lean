import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitFrameOrbit

/-! Reading the seed at u (a i b) v gives the column with
labels u a and b v. Compute both labels by the group rank.
Only the two new labels need a range check. -/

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

def before (p N s a u : PTm n) := groupRank p N s (product p N s (groupWord p N s u) a)
def after (p N s b v : PTm n) := groupRank p N s (product p N s b (groupWord p N s v))

def shiftColumn (p N s a b j : PTm n) :=
  let G := survivors p N s
  pack G (quo (quo j G) G) (before p N s a (rem (quo j G) G)) (after p N s b (rem j G))

ipra_subst before
ipra_subst after
ipra_subst shiftColumn [quo,rem,subst_ap2]

theorem labels (p N s a b m j : PTm n) (h : Γ ⊢[PRAAx] field p N)
    (ha : Γ ⊢[PRAAx] belongs p N s a) (hb : Γ ⊢[PRAAx] belongs p N s b) :
    let G := survivors p N s
    let t := quo (quo j G) G
    let u := rem (quo j G) G
    let v := rem j G
    (Γ ⊢[PRAAx] lt j (width G m)) →
    (Γ ⊢[PRAAx] lt t m ⋏ lt (before p N s a u) G ⋏ lt (after p N s b v) G) := by
  intro G t u v hj
  have pos := Common.pos_of_one_le (nonempty p N s h)
  have low := Division.quo_lt_of_lt_mul pos (lt_congr (.eqRefl _) (mul_comm _ _) hj)
  have hu : Γ ⊢[PRAAx] lt u G := (div_mod_at pos).andE₂
  have hv : Γ ⊢[PRAAx] lt v G := (div_mod_at pos).andE₂
  exact .andI (Division.quo_lt_of_lt_mul pos (lt_congr (.eqRefl _) (mul_comm _ _) low))
    (.andI (word_rank _ _ _ _ h (product_belongs _ _ _ _ _ h (word_belongs _ _ _ _ h hu) ha)).andE₁
      (word_rank _ _ _ _ h (product_belongs _ _ _ _ _ h hb (word_belongs _ _ _ _ h hv))).andE₁)

theorem shifted_term (p N s A a b i t u v : PTm n) (h : Γ ⊢[PRAAx] field p N)
    (ha : Γ ⊢[PRAAx] belongs p N s a) (hb : Γ ⊢[PRAAx] belongs p N s b)
    (hi : Γ ⊢[PRAAx] lt i (survivors p N s))
    (hu : Γ ⊢[PRAAx] lt u (survivors p N s)) (hv : Γ ⊢[PRAAx] lt v (survivors p N s)) :
    Γ ⊢[PRAAx] term p N s A (transportIndex p N s a b i) t u v ≐
      term p N s A i t (before p N s a u) (after p N s b v) := by
  have l := word_rank _ _ _ _ h (product_belongs _ _ _ _ _ h (word_belongs _ _ _ _ h hu) ha)
  have r := word_rank _ _ _ _ h (product_belongs _ _ _ _ _ h hb (word_belongs _ _ _ _ h hv))
  have e := transport_combine p N s (groupWord p N s u) (groupWord p N s v) a b i h ha hb hi
  exact recode_congr (GaussianScalarColumnSelection.cell_congr (.eqRefl _)
    (e.eqTrans (rank_congr p N s (change_congr _ _ _ l.andE₂.eqSymm r.andE₂.eqSymm (.eqRefl _))))
    (.eqRefl _))

#print axioms labels
#print axioms shifted_term

end RegularFrame

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
