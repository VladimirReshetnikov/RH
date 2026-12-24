import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSelectionTest
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBalancedScaling
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnLexScale

/-! # Invariance of selection under positive integer dilation

The list of units depends only on the order and the balance constant.
Dilation preserves whether each trial is balanced and preserves its
comparison with the input. The result allows any integral table for
the scaled column. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.SignedLex (subst_lex)
open RationalColumnComparison (column_congr)
open RationalColumnComparison (lex_scale_iff)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerBasis subst_integerBasis integerRect subst_integerRect)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_one)
open RationalMatrixAlgebra (matEq matEq_refl matEq_symm matEq_trans subst_matEq)
open RationalSignedInteger (natCode subst_natCode)
open RationalStarAlgebraTraceForm (isRatAlg subst_isRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D C X Y V W k : PTm n} {q : PTm n}

theorem passes_dilation_iff (D C k : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (hq : Γ ⊢[PRAAx] le one q)
    (eq : Γ ⊢[PRAAx] matEq Y (scaleMat (natCode q) X d one) d one) :
    Γ ⊢[PRAAx] Fm.iff (passes E e d D C Y k) (passes E e d D C X k) := by
  have tx := trial_integral D C k alg base ie ix
  have ty := trial_integral D C k alg base ie iy
  have p := product_dilation E (trialUnit E e d D C k) eq
  have b := balanced_dilation_iff C base tx ty hq p
  have ord := lex_scale_iff hq ix tx
  have sx := integer_scale q ix
  have st := integer_scale q tx
  apply Prf.iffI
  · unfold passes
    ipra_enter [h,hb] with [b,ord,iy,ty,sx,st,eq,p]
    exact ord.iffMp (column_congr iy ty sx st eq p (h.impE (b.iffMpr hb)))
  · unfold passes
    ipra_enter [h,hb] with [b,ord,iy,ty,sx,st,eq,p]
    exact column_congr sx st iy ty (matEq_symm eq) (matEq_symm p)
      (ord.iffMpr (h.impE (b.iffMp hb)))

theorem selected_dilation_iff (D C : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (hq : Γ ⊢[PRAAx] le one q)
    (eq : Γ ⊢[PRAAx] matEq Y (scaleMat (natCode q) X d one) d one) :
    Γ ⊢[PRAAx] Fm.iff (selected E e d D C Y) (selected E e d D C X) := by
  have b := balanced_dilation_iff C base ix iy hq eq
  apply Prf.iffI
  · ipra_enter [h] with [b,alg,base,ie,ix,iy,hq,eq]
    refine .andI (b.iffMp h.andE₁) ?_
    ipra_enter [hk] with [h,alg,base,ie,ix,iy,hq,eq] using
      [subst_selected,subst_isRatAlg,subst_integerBasis,subst_integerRect,
       subst_matEq,subst_scaleMat,subst_natCode,subst_trials,subst_passes]
    exact (passes_dilation_iff _ _ _ alg base ie ix iy hq eq).iffMp (selected_passes h hk)
  · ipra_enter [h] with [b,alg,base,ie,ix,iy,hq,eq]
    refine .andI (b.iffMpr h.andE₁) ?_
    ipra_enter [hk] with [h,alg,base,ie,ix,iy,hq,eq] using
      [subst_selected,subst_isRatAlg,subst_integerBasis,subst_integerRect,
       subst_matEq,subst_scaleMat,subst_natCode,subst_trials,subst_passes]
    exact (passes_dilation_iff _ _ _ alg base ie ix iy hq eq).iffMpr (selected_passes h hk)

theorem selected_scale_iff (D C : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] Fm.iff (selected E e d D C (scaleMat (natCode q) X d one))
      (selected E e d D C X) :=
  selected_dilation_iff D C alg base ie ix (integer_scale q ix) hq (matEq_refl _ d one)

theorem selected_congr (alg : Γ ⊢[PRAAx] isRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (eq : Γ ⊢[PRAAx] matEq X Y d one) (h : Γ ⊢[PRAAx] selected E e d D C X) :
    Γ ⊢[PRAAx] selected E e d D C Y :=
  (selected_dilation_iff D C alg base ie iy ix (le_refl one)
    (matEq_trans eq (matEq_symm (scaleMat_one Y d one)))).iffMp h

#print axioms passes_dilation_iff
#print axioms selected_dilation_iff
#print axioms selected_scale_iff
#print axioms selected_congr

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
