import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.LogWeightScalars
import IPRADerivations.Foundations.ChineseRemainder

/-! # Changing the clearing factor modulo a prime power

Given the residue r of a times a rational, recover the residue of
p^k times that rational. Divide out the common p-part in the natural
numbers before using an inverse in the residue ring. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open Primes (prime)
open Valuation (val)
open LogWeight (cofactorInverse subst_cofactorInverse)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_mul_congr_both)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def clearingResidue (p h k a r : PTm n) :=
  rem (cofactorInverse p h a * (r * pw p (monus k (val p a)))) (pw p h)
ipra_subst clearingResidue [subst_cofactorInverse,rem,pw,val]

theorem clearing_identity (p k a : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le (val p a) k) :
    Γ ⊢[PRAAx] pw p k * quo a (pw p (val p a)) ≐ a * pw p (monus k (val p a)) := by
  have split := (congrAp2 powF (eq_add_of_le hk) (.eqRefl p)).eqTrans (pw_add _ _ _)
  refine (congrMul split (.eqRefl _)).eqTrans ?_
  refine Prf.eqTrans ?_ (congrMul (Valuation.cof_eq hp.andE₁).eqSymm (.eqRefl _))
  ipra_ring

theorem clearing_residue (p h k a r s : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hh : Γ ⊢[PRAAx] le one h) (ha : Γ ⊢[PRAAx] le one a)
    (hs : Γ ⊢[PRAAx] lt s (pw p h))
    (e : Γ ⊢[PRAAx] rem (s * quo a (pw p (val p a))) (pw p h) ≐
      rem (r * pw p (monus k (val p a))) (pw p h)) :
    Γ ⊢[PRAAx] s ≐ clearingResidue p h k a r := by
  let q := pw p h
  let u := cofactorInverse p h a
  let b := quo a (pw p (val p a))
  have hq := le_trans hp.andE₁ (le_base_pw hh)
  have inv : Γ ⊢[PRAAx] rem (u*b) q ≐ one :=
    prime_power_inverse p h b hp hh (Valuation.cof_not_dvd hp.andE₁ (Common.pos_of_one_le ha))
  refine Prf.eqTrans ?_ (rem_mul_congr_both (Euler.N_pos hq) (.eqRefl (rem u q)) e)
  refine (Euler.rem_small hq hs).eqSymm.eqTrans ?_
  refine (congrAp2 remF (Prf.eqTrans (one_mul s).eqSymm (congrMul inv.eqSymm (.eqRefl s)))
    (.eqRefl q)).eqTrans ?_
  refine Prf.eqTrans ?_ (congrAp2 remF (by ipra_ring : Γ ⊢[PRAAx] s * (u*b) ≐ u * (s*b)) (.eqRefl q))
  exact (congrAp2 remF (mul_comm _ _) (.eqRefl q)).eqTrans (Euler.rem_mul_rem hq s (u*b))

#print axioms clearing_identity
#print axioms clearing_residue

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
