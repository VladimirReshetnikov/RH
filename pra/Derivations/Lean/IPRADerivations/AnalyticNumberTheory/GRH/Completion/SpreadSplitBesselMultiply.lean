import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselInduced
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitFrameOrigin

/-! Left multiplication on the actual list of nonsingular words.
Both directions use the same lookup and transport operations
as the two-sided ideal. -/

set_option autoImplicit false
set_option maxHeartbeats 315000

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def leftAction (f : PTm 2 → PTm 2 → PTm 2 → PTm 2 → PTm 2) :=
  let x := sndT (var 1)
  let p := fstT (fstT x)
  let N := sndT (fstT x)
  let s := sndT x
  let a := groupWord p N s (fstT (var 1))
  transportIndex p N s (f p N s a) (identity p N s) (var 0)

def multiplyLeft : PTm 2 := leftAction fun _ _ _ a => a
def undoLeft : PTm 2 := leftAction reciprocal

theorem multiply_program (p N s g : PTm n) :
    Γ ⊢[PRAAx] realizes multiplyLeft p N s (groupWord p N s g)
      (identity p N s) (pairT g (parameters p N s)) := by
  unfold realizes parameters
  ipra_enter [] using [subst_transportIndex,subst_identity,subst_groupWord]
  ipra_eval [multiplyLeft,leftAction,subst_transportIndex,subst_groupWord,subst_identity]

theorem undo_left_program (p N s g : PTm n) :
    Γ ⊢[PRAAx] realizes undoLeft p N s (reciprocal p N s (groupWord p N s g))
      (identity p N s) (pairT g (parameters p N s)) := by
  unfold realizes parameters
  ipra_enter [] using [subst_transportIndex,subst_identity,subst_groupWord,subst_reciprocal]
  ipra_eval [undoLeft,leftAction,subst_transportIndex,subst_groupWord,subst_identity,subst_reciprocal]

theorem multiply_perm (p N s g : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (hg : Γ ⊢[PRAAx] lt g (survivors p N s)) :
    Γ ⊢[PRAAx] contract multiplyLeft undoLeft (survivors p N s) (pairT g (parameters p N s)) := by
  have h := word_belongs _ _ _ _ f hg
  have k := inverse_belongs _ _ _ _ f h
  have u := unit_belongs _ _ s f
  have e := left_identity _ _ _ _ f.andE₁ f.andE₂.andE₁ u.andE₁
  have l := left_inverse _ _ _ _ f.andE₁ f.andE₂.andE₁ h.andE₁ h.andE₂
  have r := right_inverse _ _ _ _ f.andE₁ f.andE₂.andE₁ h.andE₂
  exact permutation_of_pair _ _ _ _ _ _ _ _ _ _ f h u k u l e r e
    (multiply_program _ _ _ _) (undo_left_program _ _ _ _)

#print axioms multiply_perm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
