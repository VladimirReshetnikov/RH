import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.PowerSeparation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.AuxiliaryGeometricFactor

/-! # A natural number separating the full period from all proper divisors

Add the full modulus before subtracting the negative fold. For each
proper divisor F, the resulting number is divisible by B^F − 1. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.PowerTest

open_ipra exports
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_of_balanced_add)
open LeanProofs.IPRA.Algebra.PowerDifference (gd geom_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)} {B P F d : PTm n}

def modulus (B P : PTm n) := monus (pw B P) one
def discrepancy (B P : PTm n) :=
  value samples.pos B P + monus (modulus B P) (value samples.neg B P)
ipra_subst modulus [pw,subst_ap2]
ipra_subst discrepancy [subst_value,subst_modulus]

private theorem balance (hp : Γ ⊢[PRAAx] le one P) (hb : Γ ⊢[PRAAx] le (threshold P) B) :
    Γ ⊢[PRAAx] value samples.neg B P + discrepancy B P ≐ value samples.pos B P + modulus B P := by
  have hi := small_value samples.neg (B := B) hp (by unfold threshold at hb; ipra_le! with [hb])
  unfold discrepancy modulus
  ipra_lc -natEq (eq_add_of_le (le_of_lt hi))

theorem misses (hp : Γ ⊢[PRAAx] le one P) (hb : Γ ⊢[PRAAx] le (threshold P) B) :
    Γ ⊢[PRAAx] neg (dvd (modulus B P) (discrepancy B P)) := by
  have hw := Common.pos_of_two_le (modulus_large (large hb) hp)
  have a := small_value samples.pos (B := B) hp (by unfold threshold at hb; ipra_le! with [hb])
  have b := small_value samples.neg (B := B) hp (by unfold threshold at hb; ipra_le! with [hb])
  have step := balance hp hb
  have ne := different hp hb
  ipra_enter [hit] with [hw,a,b,step,ne]
  have eq := rem_of_balanced_add hw step (.eqRefl (value samples.pos B P + modulus B P))
    (hit.eqTrans (dvd_refl _).eqSymm) (.eqRefl _)
  exact ne.impE ((Division.div_mod_of_lt hw a).andE₂.eqSymm.eqTrans
    (eq.eqSymm.eqTrans (Division.div_mod_of_lt hw b).andE₂))

theorem split (hp : Γ ⊢[PRAAx] le one P) (hb : Γ ⊢[PRAAx] le two B)
    (hf : Γ ⊢[PRAAx] le one F) (e : Γ ⊢[PRAAx] P ≐ d*F) :
    Γ ⊢[PRAAx] modulus B P ≐ modulus B F * gd (pw B F) one d := by
  have h₁ := OrderPower.pw_eq_succ hb (Common.pos_of_one_le hp)
  have h₂ := OrderPower.pw_eq_succ hb (Common.pos_of_one_le hf)
  have xy := (congrAp2 powF (e.eqTrans (mul_comm _ _)) (.eqRefl B)).eqTrans
    (pw_pow B F d).eqSymm
  unfold modulus
  ipra_lc -natEq h₁ + natEq xy + natEq (geom_sum (pw B F) d) +
    𝔞 (gd (pw B F) one d) * natEq h₂

theorem hits (hp : Γ ⊢[PRAAx] le one P) (hb : Γ ⊢[PRAAx] le (threshold P) B)
    (hf : Γ ⊢[PRAAx] le one F) (e : Γ ⊢[PRAAx] P ≐ d*F) (hd : Γ ⊢[PRAAx] le two d) :
    Γ ⊢[PRAAx] dvd (modulus B F) (discrepancy B P) := by
  have big := large hb
  have hm := modulus_large big hf
  have period := (OrderPower.cong_m (le_of_lt big) (Common.pos_of_one_le hf)).eqTrans
    (Euler.rem_small hm hm)
  have eq := periodic hp hf e hd hm period
  have eq' := (add_comm _ _).eqTrans ((balance hp hb).eqTrans (add_comm _ _))
  exact (rem_of_balanced_add (Common.pos_of_two_le hm) eq' (.eqRefl (modulus B P + value samples.pos B P)) eq.eqSymm
    (.eqRefl _)).eqTrans (dvd_of_multiple (split hp (le_of_lt big) hf e))

#print axioms subst_modulus
#print axioms subst_discrepancy
#print axioms misses
#print axioms split
#print axioms hits

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.PowerTest
