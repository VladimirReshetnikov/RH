import IPRADerivations.Foundations.HighDigitSum
import IPRADerivations.Foundations.MixedRadixExpansion

/-! # Sums over all suffixes of a fixed little-endian prefix

A prefix t below P singles out the arithmetic progression t + v P.
Appending one further digit at the high end preserves any uniform
one-digit extension count. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.PrefixSum

open_ipra exports
open HighDigitSum (terms high_at high_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)} {t P : PTm n}

def extensions (f : PTm 2) (t P V x : PTm n) :=
  ap2 (sumF (colB (terms f))) V (pairT t (pairT P x))

ipra_subst extensions

theorem single (f : PTm 2) (t P x : PTm n) :
    Γ ⊢[PRAAx] extensions f t P one x ≐ inst2 f t x := by
  unfold extensions
  refine (sum_succ _ zero _).eqTrans ((congrAdd (sum_zero _ _) (high_at _ _ _ _ _)).eqTrans ?_)
  exact (zero_add _).eqTrans (congrInst2 _ ((congrAdd (.eqRefl _) (zero_mul _)).eqTrans
    (add_zero _)) (.eqRefl _))

theorem nested (f : PTm 2) (v t P V B x : PTm n) :
    Γ ⊢[PRAAx] inst2 (pB (terms (colB (terms f)))) v (pairT B (pairT V (pairT t (pairT P x)))) ≐
      extensions f (t + v * P) (P * V) B x := by
  refine (pB_at _ _ _ _).eqTrans (sum_congr_bounded _ _ _ _ _ ?_)
  ipra_enter [_hk]
  refine (high_at _ _ _ _ _).eqTrans ((high_at _ _ _ _ _).eqTrans (Prf.eqTrans ?_
    (high_at _ _ _ _ _).eqSymm))
  exact congrInst2 _ (by ipra_ring) (.eqRefl _)

def uniform (f g : PTm 2) (P B x y C : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift P) ⟶
    extensions f (var 0) (Syn.shift P) (Syn.shift B) (Syn.shift x) ≐
      Syn.shift C * inst2 g (var 0) (Syn.shift y))

ipra_subst uniform [Syn.shift_subst,Syn.subst_shift,subst_extensions,subst_inst2]

theorem uniform_at {f g : PTm 2} {B x y C : PTm n}
    (h : Γ ⊢[PRAAx] uniform f g P B x y C) (ht : Γ ⊢[PRAAx] lt t P) :
    Γ ⊢[PRAAx] extensions f t P B x ≐ C * inst2 g t y := by
  unfold uniform at h
  ipra_elim h at t with [ht] using [subst_extensions,subst_inst2]

theorem step (f g : PTm 2) (V B x y C : PTm n) (ht : Γ ⊢[PRAAx] lt t P)
    (h : Γ ⊢[PRAAx] uniform f g (P * V) B x y C) :
    Γ ⊢[PRAAx] extensions f t P (V * B) x ≐ C * extensions g t P V y := by
  unfold extensions
  refine (high_sum _ _ _ _).eqTrans (sum_scale_bounded _ _ _ _ _ _ ?_)
  ipra_enter [hv] with [ht,h] using [subst_uniform]
  refine (nested _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_
    (congrMul (.eqRefl _) (high_at _ _ _ _ _)).eqSymm)
  exact uniform_at h (MixedRadixExpansion.append_interval ht hv)

#print axioms step

end LeanProofs.IPRA.Foundations.PrefixSum
