import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselUnitary

/-! Transfer the actual split projection to any unitary
representation of the nonsingular words. The ideal supplies
all coefficient conditions required by the Gram calculation. -/

set_option autoImplicit false
set_option maxHeartbeats 235000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalPermutationSum (contract subst_contract range_at inverse_at)
open GaussianScalarColumnSelection (cell_congr)
open SpreadSingular (field subst_field groupWord subst_groupWord groupRank subst_groupRank
  product subst_product identity subst_identity reciprocal subst_reciprocal transportIndex
  subst_transportIndex word_belongs unit_belongs inverse_belongs rank_word product_congr
  rank_congr nonempty left_identity right_identity left_inverse right_inverse)
open SpreadClassPairing (combination)
open SpreadMatrixTrace (same subst_same read)
open SpreadProjectionPairing (orthogonal)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadOrthogonalProjector (adjoint subst_adjoint)
open SpreadTranslatedUnitary (isometry subst_isometry)
open GaussianRationalHorner (canonical canonical_congr)
open GaussianRationalRightMapComposition (left_inverse_map_at)
open SpreadOrthogonalProjector (product_canonical)
open GaussianTranslatedNonconstant (recode_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem cancel_motion (D : PTm 2) (p N s M y g k : PTm n)
    (f : Γ ⊢[PRAAx] field p N)
    (h : Γ ⊢[PRAAx] unitary D (survivors p N s) M (parameters p N s) y)
    (hg : Γ ⊢[PRAAx] lt g (survivors p N s)) (hk : Γ ⊢[PRAAx] lt k (survivors p N s)) :
    let a := inst2 multiplyLeft k (pairT g (parameters p N s))
    Γ ⊢[PRAAx] same (rightMap (adjoint (inst2 D g y) M M) (inst2 D a y) M M M) (inst2 D k y) M M := by
  dsimp only
  refine SpreadMatrixTrace.chain (SpreadMatrixTrace.pre _ _ (unitary_mul h hg hk)) ?_
  unfold same SpreadMatrixTrace.row
  ipra_enter [hi,hj] with [f,h,hg,hk] using [subst_unitary,subst_field,subst_parameters,
    subst_survivors,subst_rightMap,subst_adjoint]
  exact (left_inverse_map_at _ _ _ _ _ _ _ _ (unitary_at h hg).andE₁ hi hj).eqTrans
    (recode_eq _ (unitary_canonical D _ _ _ _ _ _ _ _ f h hk hi hj))

theorem ideal_regular (D : PTm 2) (p N s A m M y : PTm n)
    (f : Γ ⊢[PRAAx] field p N)
    (h : Γ ⊢[PRAAx] unitary D (survivors p N s) M (parameters p N s) y) :
    Γ ⊢[PRAAx] regular multiplyLeft undoLeft inverseIndex D (survivors p N s)
      (RegularFrame.ideal p N s A m) M (parameters p N s) y := by
  unfold regular
  ipra_enter [hg] with [f,h] using [subst_unitary,subst_field,subst_survivors,
    subst_regular_row,RegularFrame.subst_ideal,subst_parameters]
  refine .andI (.andI (multiply_perm _ _ _ _ f hg) ?_) (.andI
    (inverse_bounds _ _ _ _ f hg).andE₁ (.andI (ideal_inverse _ _ _ _ _ _ f hg)
      (ideal_match _ _ _ _ _ _ f hg)))
  ipra_enter [hk] with [f,h,hg] using [subst_unitary,subst_field,subst_survivors,
    subst_parameters,subst_same,subst_rightMap,subst_adjoint]
  exact cancel_motion D _ _ _ _ _ _ _ f h hg hk

theorem ideal_action (D : PTm 2) (p N s A m M y : PTm n)
    (f : Γ ⊢[PRAAx] field p N)
    (h : Γ ⊢[PRAAx] unitary D (survivors p N s) M (parameters p N s) y) :
    Γ ⊢[PRAAx] orthogonal (combination firstRow D (survivors p N s) M
      (RegularFrame.ideal p N s A m) y) M :=
  regular_projection _ _ _ _ _ _ _ _ _ (RegularFrame.ideal_projection _ _ _ _ _)
    (nonempty _ _ _ f) (ideal_regular D p N s A m M y f h)

#print axioms ideal_regular
#print axioms ideal_action

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
