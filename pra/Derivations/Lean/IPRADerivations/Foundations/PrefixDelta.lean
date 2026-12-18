import IPRADerivations.Foundations.PrefixWeights
import IPRADerivations.Foundations.SignedIncidence

/-! # Eliminating a prescribed low word from a sum

After grouping by low word, the Kronecker delta leaves exactly the
sum over high words. The weights can be signed. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.PrefixSum

open_ipra exports
open HighDigitSum (high_at high_sum terms)
open NaturalGram (dot dot_symm)
open SignedIncidence (weighted)

variable {n : ℕ} {Γ : List (Fm PTm n)} {t P : PTm n}

def prefixTest := low (eqb (var 1) (var 0))

theorem prefixTest_at (u P t : PTm n) :
    Γ ⊢[PRAAx] inst2 prefixTest u (pairT P t) ≐ eqb t (rem u P) := by
  refine (low_at _ _ _ _).eqTrans ?_
  ipra_eval []

theorem prescribed (f : PTm 2) (V x : PTm n) (ht : Γ ⊢[PRAAx] lt t P) :
    Γ ⊢[PRAAx] dot f prefixTest (P * V) x (pairT P t) ≐ extensions f t P V x := by
  refine (dot_symm _ _ _ _ _).eqTrans ((high_sum _ _ _ _).eqTrans ?_)
  refine Prf.eqTrans (sum_congr_bounded _ _ _ _ _ ?_)
    ((sum_delta (pB (terms f)) ht).eqTrans (pB_at _ _ _ _))
  ipra_enter [hu]
  refine (pB_at _ _ _ _).eqTrans ((extend_weight _ _ _ _ _ hu).eqTrans ?_)
  rw [inst2_dB]
  ipra_rw [fst_pair,snd_pair,pB_at] using [subst_inst2]
  exact congrMul (by ipra_eval []) (.eqRefl _)

def signedSuffix (f : ZB) : ZB := ⟨colB (terms f.pos),colB (terms f.neg)⟩

theorem signedSuffix_at (f : ZB) (v t P x : PTm n) :
    ZT.toZ Γ ((signedSuffix f).val v (pairT t (pairT P x))) = ZT.toZ Γ (f.val (t + v * P) x) := by
  simp only [ZB.toZ_val,signedSuffix]
  rw [natEq (high_at _ _ _ _ _),natEq (high_at _ _ _ _ _)]

theorem signed_prescribed (f : ZB) (V x : PTm n) (ht : Γ ⊢[PRAAx] lt t P) :
    Γ ⊢[PRAAx] ZT.eq ((weighted f prefixTest).sum (P * V) (pairT x (pairT P t)))
      ((signedSuffix f).sum V (pairT t (pairT P x))) := by
  apply ZT.derive
  simp only [ZB.toZ_sum,weighted]
  have h := prescribed f.pos V x ht
  have k := prescribed f.neg V x ht
  unfold dot at h k
  rw [natEq h,natEq k]
  rfl

#print axioms signed_prescribed

end LeanProofs.IPRA.Foundations.PrefixSum
