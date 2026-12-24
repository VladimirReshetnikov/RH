import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLeastAssociate

/-! # The least balanced associate passes its own selection test

A trial from the minimum multiplies the original input by a product
of two units. Thus its comparison follows from the minimum property
at the original input, even if that product lies outside the list. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalBlockAlgebraDeterminant (isRatField)
open RationalDeterminantFamily (boundedEntries)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalOrthogonalBasis (vecZero)
open LeanProofs.IPRA.Foundations.SignedLex (lex subst_lex)
open RationalColumnComparison (reader)
open RationalBlockAlgebraDeterminant (subst_isRatField)
open RationalDeterminantFamily (subst_boundedEntries)
open RationalIntegralBlocks (subst_integerBasis subst_integerRect)
open RationalMatrixAlgebra (matEq_symm)
open RationalOrthogonalBasis (subst_vecZero)
open RationalSelectedTests (algMul_assoc)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D C X Y V W k : PTm n}

theorem minimum_trial (k : PTm n) (field : Γ ⊢[PRAAx] isRatField E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (cap : Γ ⊢[PRAAx] boundedEntries E d d D) (hd : Γ ⊢[PRAAx] le one d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (live : Γ ⊢[PRAAx] neg (vecZero X d))
    (bx : Γ ⊢[PRAAx] balanced E d C X)
    (bt : Γ ⊢[PRAAx] balanced E d C (trial E e d D C (minimum E e d D C X) k)) :
    Γ ⊢[PRAAx] lex reader (minimum E e d D C X) (trial E e d D C (minimum E e d D C X) k) d := by
  have alg := field.andE₁.andE₁
  have im := minimum_integral D C alg base ie ix
  have prod := inverse_mul field.andE₁ base (minimum_unit D C X alg base ie) (trial_unit D C k alg base ie)
  exact minimum_le field base ie cap hd ix live bx (trial_integral D C k alg base ie im) bt prod
    (matEq_symm (algMul_assoc alg X (minimumUnit E e d D C X) (trialUnit E e d D C k)))

theorem minimum_selected (field : Γ ⊢[PRAAx] isRatField E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (cap : Γ ⊢[PRAAx] boundedEntries E d d D) (hd : Γ ⊢[PRAAx] le one d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (live : Γ ⊢[PRAAx] neg (vecZero X d))
    (bx : Γ ⊢[PRAAx] balanced E d C X) :
    Γ ⊢[PRAAx] selected E e d D C (minimum E e d D C X) := by
  refine .andI (candidate_balanced D (candidateIndex E e d D C X) field.andE₁.andE₁ base ie ix bx) ?_
  ipra_enter [_hk] with [field,base,ie,cap,hd,ix,live,bx] using
    [subst_isRatField,subst_integerBasis,subst_integerRect,subst_boundedEntries,
     neg,subst_vecZero,subst_balanced,subst_minimum,subst_trials,subst_passes]
  unfold passes
  ipra_enter [bt] with [field,base,ie,cap,hd,ix,live,bx]
  exact minimum_trial _ field base ie cap hd ix live bx bt

#print axioms minimum_trial
#print axioms minimum_selected

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
