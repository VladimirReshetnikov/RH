import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitFrameClosure

/-! Project onto the span of the full orbit. Both the
projection and its dimension are computed, with no
certificate for the translated columns. -/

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

def ideal (p N s A m : PTm n) :=
  let G := survivors p N s
  onto (orbit p N s A m) G (width G m)

def size (p N s A m : PTm n) :=
  let G := survivors p N s
  rank (orbit p N s A m) G (width G m)

ipra_subst ideal
ipra_subst size

theorem ideal_projection (p N s A m : PTm n) :
    Γ ⊢[PRAAx] orthogonal (ideal p N s A m) (survivors p N s) :=
  projection _ _ _ (orbit_shape p N s A m)

theorem ideal_trace (p N s A m : PTm n) :
    Γ ⊢[PRAAx] SpreadMatrixTrace.tr (ideal p N s A m) (survivors p N s) ≐
      GaussianRationalNaturalScale.naturalPoint (size p N s A m) :=
  trace _ _ _ (orbit_shape p N s A m)

theorem ideal_stable (f : PTm 2) (p N s A m a b z : PTm n) (h : Γ ⊢[PRAAx] field p N)
    (ha : Γ ⊢[PRAAx] belongs p N s a) (hb : Γ ⊢[PRAAx] belongs p N s b)
    (hf : Γ ⊢[PRAAx] realizes f p N s a b z) :
    let G := survivors p N s
    let P := ideal p N s A m
    Γ ⊢[PRAAx] stable f P P G G z := by
  refine stable_onto f (orbit p N s A m) _ (width (survivors p N s) m) _ (in_range _ _ _ _ _ _ _ h ha hb hf) ?_
  unfold stable contains same row
  ipra_enter [hi,hj] with [h,ha,hb,hf] using [subst_cell,subst_rightMap,subst_move,subst_onto,
    subst_orbit,subst_width,subst_survivors,subst_field,subst_belongs,subst_realizes]
  exact fixed_column _ _ _ _ _ _ _ _ _ _ _ h ha hb hf hi hj

theorem ideal_invariant (f g : PTm 2) (p N s A m a b c d z i j : PTm n) (h : Γ ⊢[PRAAx] field p N)
    (ha : Γ ⊢[PRAAx] belongs p N s a) (hb : Γ ⊢[PRAAx] belongs p N s b)
    (hc : Γ ⊢[PRAAx] belongs p N s c) (hd : Γ ⊢[PRAAx] belongs p N s d)
    (hf : Γ ⊢[PRAAx] realizes f p N s a b z) (hg : Γ ⊢[PRAAx] realizes g p N s c d z)
    (perm : Γ ⊢[PRAAx] contract f g (survivors p N s) z)
    (hi : Γ ⊢[PRAAx] lt i (survivors p N s)) (hj : Γ ⊢[PRAAx] lt j (survivors p N s)) :
    let P := ideal p N s A m
    Γ ⊢[PRAAx] cell P (inst2 f i z) (inst2 f j z) ≐ cell P i j :=
  invariant _ _ _ _ _ _ _ perm (ideal_projection _ _ _ _ _).andE₁
    (ideal_stable f _ _ _ _ _ _ _ _ h ha hb hf)
    (ideal_stable g _ _ _ _ _ _ _ _ h hc hd hg) hi hj

#print axioms ideal_projection
#print axioms ideal_trace
#print axioms ideal_stable
#print axioms ideal_invariant

end RegularFrame

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
