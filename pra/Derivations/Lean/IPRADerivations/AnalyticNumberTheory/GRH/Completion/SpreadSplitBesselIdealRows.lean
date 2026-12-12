import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselAddresses

/-! Right translation by k takes the pair (g,k⁻¹) to (gk,1).
Invariance of the actual two-sided ideal therefore gives
the inverse-column formula for the regular projection. -/

set_option autoImplicit false
set_option maxHeartbeats 215000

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

theorem ideal_translation (p N s A m g k : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (hg : Γ ⊢[PRAAx] lt g (survivors p N s)) (hk : Γ ⊢[PRAAx] lt k (survivors p N s)) :
    let P := RegularFrame.ideal p N s A m
    let z := parameters p N s
    Γ ⊢[PRAAx] cell P (inst2 translate g (SpreadClassMass.key k zero z zero)) zero ≐
      cell P g (inst2 inverseIndex k z) := by
  intro P z
  have t := inverse_bounds p N s k f hk
  have w := word_belongs _ _ _ _ f hk
  have u := unit_belongs p N s f
  have a := RegularFrame.ideal_invariant _ _ p N s A m _ _ _ _ _ _ _ f
    u w u (inverse_belongs _ _ _ _ f w) (translate_program _ _ _ _ _ _) (undo_program _ _ _ _ _ _)
    (translation_perm p N s k zero zero f hk) hg t.andE₁
  exact (cell_congr (.eqRefl _) (.eqRefl _) t.andE₂.eqSymm).eqTrans a

theorem ideal_inverse (p N s A m k : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (hk : Γ ⊢[PRAAx] lt k (survivors p N s)) :
    let P := RegularFrame.ideal p N s A m
    Γ ⊢[PRAAx] cell P zero (inst2 inverseIndex k (parameters p N s)) ≐ cell P k zero :=
  (ideal_translation p N s A m zero k f (nonempty _ _ _ f) hk).eqSymm.eqTrans
    (cell_congr (.eqRefl _) (RegularFrame.translate_zero _ _ _ _ f hk) (.eqRefl _))

theorem ideal_match (p N s A m g : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (hg : Γ ⊢[PRAAx] lt g (survivors p N s)) :
    Γ ⊢[PRAAx] match_column multiplyLeft inverseIndex (survivors p N s)
      (RegularFrame.ideal p N s A m) (parameters p N s) g := by
  unfold match_column
  ipra_enter [hk] with [f,hg] using [subst_field,subst_survivors,subst_parameters,RegularFrame.subst_ideal]
  exact (cell_congr (.eqRefl _) (multiply_agrees _ _ _ _ _ f hg hk) (.eqRefl _)).eqTrans
    (ideal_translation _ _ _ _ _ _ _ f hg hk)

#print axioms ideal_inverse
#print axioms ideal_match

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
