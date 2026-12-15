import IPRADerivations.Algebra.FiniteSeries.FourierProduct
import IPRADerivations.Algebra.FiniteSeries.FourierSpecialize
import IPRADerivations.Algebra.FiniteSeries.Extend

/-! # Reading row h of a Fourier matrix from the h-th power of the root -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem coeff_hom_identity (q F R S x : PTm n) :
    Γ ⊢[PRAAx] coeffHom (var 0) q F R S q F R S x :=
  .andI (.eqRefl _) (.andI (.eqRefl _) (.andI (.allI (.allI (.eqRefl _))) (.allI (.allI (.eqRefl _)))))

theorem hom_scale_identity (q F x a : PTm n) :
    Γ ⊢[PRAAx] homScale (var 0) q F q F x a a :=
  .allI (.eqRefl _)

theorem linear_form_of_entries (q F R S N t A B V : PTm n)
    (row : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      entry (Syn.shift A) (var 0) ≐ entry (Syn.shift B) (var 0))) :
    Γ ⊢[PRAAx] linearForm q F R S N t A V ≐ linearForm q F R S N t B V := by
  refine jet_sum_congr _ _ _ _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_formData]
  refine (form_at _ _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (form_at _ _ _ _ _ _ _ _).eqSymm)
  exact jet_act_congr _ _ _ _ _ (row.allOpen.wk.impE hi) (.eqRefl _)

theorem fourier_argument_row (q F R S Z d L t m K a w c h : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] le two m) (hh : Γ ⊢[PRAAx] lt h m)
    (hc : Γ ⊢[PRAAx] lt c w) (hL : Γ ⊢[PRAAx] le L (t*w)) :
    Γ ⊢[PRAAx] fourierArgument q F R S d L t m K a w c (coeffPower q F R S Z h) ≐
      networkForm q F R S d L (copyMatrix q F t m w (fourierTable q F R S t m Z K a)) (w*h+c) := by
  refine linear_form_of_entries _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [hu] with [hq,hF,hR,hm,hh,hc,hL] using
    [subst_entry,subst_copyMatrix,subst_fourierTable,subst_coeffPower,pw]
  ipra_scope u sh Δ shifting [q,F,R,S,Z,d,L,t,m,K,a,w,c,h]
  exact specialize_fourier_copy (var 0) q' F' R' S' q' F' R' S' zero _ Z' a' a' t' m' K' w' h' c' u
    hq hF hR (coeff_hom_identity _ _ _ _ _) (hom_scale_identity _ _ _ _) (.eqRefl _) hm hh hc
    (le_trans hu hL)

#print axioms coeff_hom_identity
#print axioms hom_scale_identity
#print axioms linear_form_of_entries
#print axioms fourier_argument_row

end LeanProofs.IPRA.Algebra.FiniteSeries
