import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.LogWeightGcd
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerInverse
import IPRADerivations.Core.SubstCommand

/-! # Coherent scalar weights for two integrations

Choose the first weight using only the inner index r. For every
second index s, remove the combined valuation from r+s+[s=1]
before inverting the two prime-to-p cofactors. This leaves one
factor of p outside the second weight. Neither identity cancels
a power of p in the residue ring. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.LogWeight

open_ipra
open Primes (prime)
open Valuation (val)
open ModularArithmetic (primePowerInverse subst_primePowerInverse prime_power_inverse prime_power_inverse_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cofactorInverse (p h x : PTm n) :=
  primePowerInverse p h (quo x (pw p (val p x)))
ipra_subst cofactorInverse [subst_primePowerInverse,quo,pw,val]

def innerWeight (p h r : PTm n) :=
  let k := p + r * pred (pw p two)
  cofactorInverse p h k * pw p (monus (succ r) (val p k))
ipra_subst innerWeight [subst_cofactorInverse,pw,val]

def outerWeight (p h r s : PTm n) :=
  let I := pred (pw p two)
  let k := p + r*I
  let j := succ p + (r+s)*I
  cofactorInverse p h j * (cofactorInverse p h k *
    pw p (monus ((r+s) + eqb s one) (val p (k*j))))
ipra_subst outerWeight [subst_cofactorInverse,pw,val,subst_eqb]

theorem cofactor_inverse_mul (p h x a : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hh : Γ ⊢[PRAAx] le one h) (hx : Γ ⊢[PRAAx] le one x) :
    let q := pw p h
    Γ ⊢[PRAAx] rem (x * (cofactorInverse p h x * a)) q ≐ rem (pw p (val p x) * a) q := by
  have hq := le_trans hp.andE₁ (le_base_pw hh)
  have inv := prime_power_inverse p h _ hp hh
    (Valuation.cof_not_dvd hp.andE₁ (Common.pos_of_one_le hx))
  refine (congrAp2 remF (congrMul (Valuation.cof_eq hp.andE₁) (.eqRefl _)) (.eqRefl _)).eqTrans ?_
  refine (congrAp2 remF (by ipra_ring) (.eqRefl _)).eqTrans
    ((Euler.rem_mul_rem hq (pw p (val p x) * a)
      (cofactorInverse p h x * quo x (pw p (val p x)))).eqSymm.eqTrans ?_)
  exact congrAp2 remF ((congrMul (.eqRefl _) inv).eqTrans (by ipra_ring)) (.eqRefl _)

theorem inner_weight (p h r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h3 : Γ ⊢[PRAAx] le (succ two) p) (hh : Γ ⊢[PRAAx] le one h) :
    let q := pw p h
    let k := p + r * pred (pw p two)
    Γ ⊢[PRAAx] rem (k * innerWeight p h r) q ≐ rem (pw p (succ r)) q := by
  intro q k
  have hk : Γ ⊢[PRAAx] le one k :=
    le_trans (le_trans Common.one_le_two hp.andE₁) (le_add_right _ _)
  have e := eq_add_of_le (inner_val_le p r (succ r) h3 (le_succ_self _) (Common.one_le_succ _))
  refine (cofactor_inverse_mul p h k _ hp hh hk).eqTrans ?_
  exact congrAp2 remF ((pw_add _ _ _).eqSymm.eqTrans
    (congrAp2 powF e.eqSymm (.eqRefl _))) (.eqRefl _)

theorem inner_weight_zero (p h : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] innerWeight p h zero ≐ one := by
  let k := p + zero * pred (pw p two)
  let w := quo k (pw p (val p k))
  have h2 := hp.andE₁
  have hq := le_trans h2 (le_base_pw hh)
  have e : Γ ⊢[PRAAx] k ≐ p := by unfold k; ipra_ring
  have v : Γ ⊢[PRAAx] val p k ≐ one :=
    (ValuationMul.val_congr p (e.eqTrans (Common.pw_one p).eqSymm)).eqTrans
      (WeightedMangoldt.val_pw _ h2)
  have hv := (congrAp2 powF v (.eqRefl p)).eqTrans (Common.pw_one p)
  have hw : Γ ⊢[PRAAx] w ≐ one := by
    refine Common.mul_cancel_eq (ValuationMul.p_pos h2) ?_
    exact (congrMul hv.eqSymm (.eqRefl _)).eqTrans
      ((Valuation.cof_eq h2).eqSymm.eqTrans (e.eqTrans (by ipra_ring)))
  have inv : Γ ⊢[PRAAx] rem (cofactorInverse p h k * w) (pw p h) ≐ one :=
    prime_power_inverse p h _ hp hh (Valuation.cof_not_dvd h2 (Common.pos_of_one_le
      (le_congr (.eqRefl _) e.eqSymm (le_trans Common.one_le_two h2))))
  have u := (Euler.rem_small hq (prime_power_inverse_lt p h w hp hh)).eqSymm.eqTrans
    ((congrAp2 remF ((congrMul (.eqRefl _) hw).eqTrans (Common.mul_one_right _)).eqSymm
      (.eqRefl _)).eqTrans inv)
  exact (congrMul u ((congrAp2 powF ((congrMonus (.eqRefl one) v).eqTrans
    (monus_self _)) (.eqRefl _)).eqTrans (pw_zero _))).eqTrans (one_mul _)

private theorem outer_exponent (p r s k j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k) (hj : Γ ⊢[PRAAx] le one j)
    (ik : Γ ⊢[PRAAx] le (val p k) (succ r))
    (both : Γ ⊢[PRAAx] le (val p (k*j)) ((r+s) + eqb s one)) :
    Γ ⊢[PRAAx] succ (val p j + monus ((r+s) + eqb s one) (val p (k*j))) ≐
      monus (succ r) (val p k) + (s + eqb s one) := by
  have prod := ValuationMul.val_mul hp (Common.pos_of_one_le hk) (Common.pos_of_one_le hj)
  ipra_lc natEq (eq_add_of_le ik) - natEq (eq_add_of_le both) - natEq prod

theorem outer_weight (p h r s : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h3 : Γ ⊢[PRAAx] le (succ two) p) (hh : Γ ⊢[PRAAx] le one h)
    (hl : Γ ⊢[PRAAx] le one (r+s)) :
    let q := pw p h
    let j := succ p + (r+s) * pred (pw p two)
    Γ ⊢[PRAAx] rem (j * (p * outerWeight p h r s)) q ≐
      rem (innerWeight p h r * pw p (s + eqb s one)) q := by
  intro q j
  let k := p + r * pred (pw p two)
  let b := monus ((r+s) + eqb s one) (val p (k*j))
  let u := cofactorInverse p h k
  have hk : Γ ⊢[PRAAx] le one k :=
    le_trans (le_trans Common.one_le_two hp.andE₁) (le_add_right _ _)
  have hj : Γ ⊢[PRAAx] le one j := le_trans (Common.one_le_succ _) (le_add_right _ _)
  have e := outer_exponent p r s k j hp hk hj
    (inner_val_le p r (succ r) h3 (le_succ_self _) (Common.one_le_succ _))
    (log_weight_val p r s hp h3 hl)
  have ex := (pw_succ p (val p j + b)).eqSymm.eqTrans
    ((congrAp2 powF e (.eqRefl _)).eqTrans (pw_add _ _ _))
  change Γ ⊢[PRAAx] rem (j * (p * (cofactorInverse p h j * (u * pw p b)))) q ≐
    rem (u * pw p (monus (succ r) (val p k)) * pw p (s + eqb s one)) q
  refine (congrAp2 remF (by ipra_ring) (.eqRefl _)).eqTrans
    ((cofactor_inverse_mul p h j (p * (u * pw p b)) hp hh hj).eqTrans ?_)
  refine congrAp2 remF ?_ (.eqRefl _)
  refine Prf.eqTrans ?_ ((congrMul (.eqRefl u) ex).eqTrans (mul_assoc _ _ _).eqSymm)
  ipra_rw [pw_add p (val p j) b] using [pw]
  ipra_ring

#print axioms cofactor_inverse_mul
#print axioms inner_weight
#print axioms inner_weight_zero
#print axioms outer_weight

end LeanProofs.IPRA.AnalyticNumberTheory.LogWeight
