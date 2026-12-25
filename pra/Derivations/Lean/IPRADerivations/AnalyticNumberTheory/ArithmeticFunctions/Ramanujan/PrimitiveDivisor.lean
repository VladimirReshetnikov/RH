import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.PowerDiscrepancy
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.FactorVector

/-! # A primitive prime divisor from the Ramanujan sum

Divide B^P − 1 by its gcd with the discrepancy. At a proper period F
the discarded gcd contains B^F − 1. A prime still present must then
divide the geometric quotient, which is P/F modulo that prime.
Choosing B divisible by P rules this out. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.PowerTest

open_ipra exports
open Primes (prime lpf)
open FactorVector (lpf_prime' lpf_dvd' subst_lpf)
open ModularArithmetic (geometric_factor_nontrivial)

variable {n : ℕ} {Γ : List (Fm PTm n)} {B P F d q : PTm n}

def remaining (B P : PTm n) :=
  quo (modulus B P) (gcd (modulus B P) (discrepancy B P))
ipra_subst remaining [quo,subst_ap2,↓Gcd.subst_gcd,subst_modulus,subst_discrepancy]

def primitivePrime (B P : PTm n) := lpf (remaining B P)
ipra_subst primitivePrime [subst_lpf,subst_remaining]

private theorem remaining_large (hp : Γ ⊢[PRAAx] le one P)
    (hb : Γ ⊢[PRAAx] le (threshold P) B) : Γ ⊢[PRAAx] le two (remaining B P) := by
  have h := Gcd.gcd_dvd_all (Γ := Γ) (modulus B P) (discrepancy B P)
  have eq := factor_of_dvd h.andE₁
  have pos := le_trans Common.one_le_two (modulus_large (large hb) hp)
  have ne := misses hp hb
  refine Order.lt_of_le_of_ne (OrderTactics.one_le_of_mul_right (le_congr (.eqRefl _) eq pos)) ?_
  ipra_enter [ht] with [eq,h,ne]
  have same := eq.eqTrans ((congrMul (.eqRefl _) ht.eqSymm).eqTrans (Common.mul_one_right _))
  exact ne.impE (dvd_congr_left same.eqSymm h.andE₂)

private theorem divides_modulus (h : Γ ⊢[PRAAx] dvd q (remaining B P)) :
    Γ ⊢[PRAAx] dvd q (modulus B P) := by
  have eq := factor_of_dvd (Gcd.gcd_dvd_all (Γ := Γ) (modulus B P) (discrepancy B P)).andE₁
  exact dvd_trans_all h (dvd_of_multiple (eq.eqTrans (mul_comm _ _)))

private theorem divide_quotient {W G D R T : PTm n}
    (pos : Γ ⊢[PRAAx] le one D) (splitW : Γ ⊢[PRAAx] W ≐ D*T)
    (full : Γ ⊢[PRAAx] W ≐ G*R) (part : Γ ⊢[PRAAx] dvd D G) :
    Γ ⊢[PRAAx] dvd R T := by
  have h := Common.mul_cancel_eq (Common.pos_of_one_le pos)
    (splitW.eqSymm.eqTrans (full.eqTrans ((congrMul (factor_of_dvd part) (.eqRefl R)).eqTrans
      (mul_assoc _ _ _))))
  exact dvd_of_multiple (h.eqTrans (mul_comm _ _))

theorem excludes (hp : Γ ⊢[PRAAx] le one P) (hb : Γ ⊢[PRAAx] le (threshold P) B)
    (hq : Γ ⊢[PRAAx] le two q) (div : Γ ⊢[PRAAx] dvd q (remaining B P))
    (miss : Γ ⊢[PRAAx] neg (dvd q P)) (hf : Γ ⊢[PRAAx] le one F)
    (e : Γ ⊢[PRAAx] P ≐ d*F) (hd : Γ ⊢[PRAAx] le two d) :
    Γ ⊢[PRAAx] neg (rem (pw B F) q ≐ rem one q) := by
  have fact := split hp (le_of_lt (large hb)) hf e
  have g := gcd_greatest_of_dvd (dvd_of_multiple fact) (hits hp hb hf e hd)
  have pos := le_trans Common.one_le_two (modulus_large (large hb) hf)
  have full := factor_of_dvd (Gcd.gcd_dvd_all (Γ := Γ) (modulus B P) (discrepancy B P)).andE₁
  have step := dvd_trans_all div (divide_quotient pos fact full g)
  exact geometric_factor_nontrivial (le_of_lt hd) hq step
    (.impI (miss.wk.impE (dvd_trans_all .hyp0 (dvd_of_multiple e.wk))))

theorem primitive_prime (hp : Γ ⊢[PRAAx] le one P) (hb : Γ ⊢[PRAAx] le (threshold P) B)
    (base : Γ ⊢[PRAAx] dvd P B) :
    let q := primitivePrime B P
    Γ ⊢[PRAAx] prime q ⋏ neg (dvd q B) ⋏ (Order.ord B q ≐ P) := by
  intro q
  have size := remaining_large hp hb
  have hq : Γ ⊢[PRAAx] prime q := lpf_prime' size
  have div : Γ ⊢[PRAAx] dvd q (remaining B P) := lpf_dvd' size
  have dw := divides_modulus div
  have big := le_of_lt (large hb)
  have pos := Common.pos_of_one_le hp
  have miss : Γ ⊢[PRAAx] neg (dvd q B) := by
    have eq : Γ ⊢[PRAAx] pw B P ≐ one + modulus B P :=
      (OrderPower.pw_eq_succ big pos).eqTrans (by unfold modulus; ipra_ring)
    ipra_enter [hit] with [hq,dw,hp,eq]
    have power := dvd_trans_all hit (Common.dvd_pw B hp)
    exact (Common.not_dvd_one hq.andE₁).impE (dvd_sub_all (dvd_congr eq power) dw)
  have off : Γ ⊢[PRAAx] neg (dvd q P) := .impI (miss.wk.impE (dvd_trans_all .hyp0 base.wk))
  have cop := Gcd.coprime_symm (gcd_prime hq miss)
  have hit := Order.order_cong cop (prime_eq_succ_pred hq)
  have factor := Order.order_dvd_of_pow cop (prime_eq_succ_pred hq)
    (rem_congr_of_dvd dw (OrderPower.cong_m big pos))
  have eq := (factor_of_dvd factor).eqTrans (mul_comm _ _)
  have hd := OrderTactics.one_le_of_mul_left (le_congr (.eqRefl _) eq hp)
  have hf : Γ ⊢[PRAAx] le one (Order.ord B q) := Common.one_le_succ _
  refine .andI hq (.andI miss ?_)
  ipra_rcases lt_or_eq_of_le hd as hi | one' with [hp,hb,hq,div,off,hf,eq,hit]
  · exact .botE _ ((excludes hp hb hq.andE₁ div off hf eq hi).impE hit)
  exact (eq.eqTrans ((congrMul one'.eqSymm (.eqRefl _)).eqTrans (one_mul _))).eqSymm

#print axioms subst_remaining
#print axioms subst_primitivePrime
#print axioms excludes
#print axioms primitive_prime

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.PowerTest
