import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselInduced
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitFrameOrigin
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitBesselMultiply

/-! Identify left multiplication by g at k with right
multiplication by k at g. Compute the inverse address by
undoing the right translation at the identity. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def inverseIndex : PTm 2 :=
  inst2 reverseTranslate zero (SpreadClassMass.key (var 0) zero (var 1) zero)

theorem inverse_read (k z : PTm n) :
    Γ ⊢[PRAAx] inst2 inverseIndex k z ≐ inst2 reverseTranslate zero (SpreadClassMass.key k zero z zero) := by
  change Γ ⊢[PRAAx] Syn.subst ![k,z] inverseIndex ≐ _
  simp only [inverseIndex,subst_inst2,SpreadClassMass.subst_key,PTm.subst_zero,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  exact .eqRefl _

theorem multiply_agrees (p N s g k : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (hg : Γ ⊢[PRAAx] lt g (survivors p N s)) (hk : Γ ⊢[PRAAx] lt k (survivors p N s)) :
    let z := parameters p N s
    Γ ⊢[PRAAx] inst2 multiplyLeft k (pairT g z) ≐ inst2 translate g (SpreadClassMass.key k zero z zero) := by
  intro z
  have w := word_belongs _ _ _ _ f hg
  have u := SpreadSingular.product_belongs _ _ _ _ _ f w (word_belongs _ _ _ _ f hk)
  have a := right_identity _ _ _ _ f.andE₁ f.andE₂.andE₁ u.andE₁
  have b := left_identity _ _ _ _ f.andE₁ f.andE₂.andE₁ w.andE₁
  refine (run _ _ _ _ _ _ _ k (multiply_program _ _ _ _)).eqTrans (Prf.eqTrans ?_
    (run _ _ _ _ _ _ _ g (translate_program _ _ _ _ _ _)).eqSymm)
  exact rank_congr _ _ _ (a.eqTrans (product_congr _ _ _ b (.eqRefl _)).eqSymm)

theorem inverse_bounds (p N s k : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (hk : Γ ⊢[PRAAx] lt k (survivors p N s)) :
    let z := parameters p N s
    let l := inst2 inverseIndex k z
    Γ ⊢[PRAAx] lt l (survivors p N s) ⋏ inst2 translate l (SpreadClassMass.key k zero z zero) ≐ zero := by
  intro z l
  have perm := translation_perm p N s k zero zero f hk
  have h := nonempty p N s f
  have e := inverse_read (Γ := Γ) k z
  exact .andI (lt_congr e.eqSymm (.eqRefl _) (range_at _ _ _ _ perm.andE₂.andE₁ h))
    ((congrInst2 translate e (.eqRefl _)).eqTrans (inverse_at _ _ _ _ _ perm.andE₂.andE₂.andE₂ h))

#print axioms multiply_agrees
#print axioms inverse_bounds

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
