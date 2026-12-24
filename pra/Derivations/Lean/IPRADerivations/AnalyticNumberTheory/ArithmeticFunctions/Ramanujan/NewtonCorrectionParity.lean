import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonUnitMatrix
import IPRADerivations.Combinatorics.NewtonBernoulliReflection

/-! # Reflection of the corrected Newton coefficients

Reflection interchanges the two equality tests in the correction. Its sign
is opposite to that of the degree-(e+1) coefficient, so the sum and
difference recover the two terms after doubling. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix

open_ipra
open LeanProofs.IPRA.Combinatorics.BellPascalInversion (ev od ev_succ)
open LeanProofs.IPRA.Combinatorics.BinomialLinear (sign sign_sq sign_succ)
open LeanProofs.IPRA.Combinatorics.NewtonBernoulli (beta reflection)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N a : PTm n}

private theorem eqb_cross {x y u v : PTm n} (h : Γ ⊢[PRAAx] x + y ≐ u + v) :
    Γ ⊢[PRAAx] eqb x v ≐ eqb y u := by
  have shift (s t d : PTm n) : Γ ⊢[PRAAx] eqb (s+d) (t+d) ≐ eqb s t :=
    congrMonus (.eqRefl one) (congrAdd (monus_add_add s t d) (monus_add_add t s d))
  exact (shift x v y).eqSymm.eqTrans ((Common.congrEqb h (add_comm v y)).eqTrans
    ((shift u y v).eqTrans (eqb_comm u y)))

theorem correction_eq (N e a : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (correction N e a)
      (sign e * ZT.ofNat (eqb a one) + ZT.ofNat (eqb a (pred N))) := by
  have bit : Γ ⊢[PRAAx] le (par e) one :=
    le_congr (ev_succ e) (.eqRefl _) (Common.monus_le_self _ _)
  have z : Γ ⊢[PRAAx] eqb (par e) zero ≐ ev e :=
    congrMonus (.eqRefl one)
      ((congrAdd (monus_zero (par e)) (zero_le (par e))).eqTrans (add_zero _))
  have o : Γ ⊢[PRAAx] eqb (par e) one ≐ od e :=
    (congrMonus (.eqRefl one) ((congrAdd bit (.eqRefl (monus one (par e)))).eqTrans
      (zero_add _))).eqTrans (Common.monus_monus_of_le bit)
  ipra_lc [correction,sign,ev,od] 𝔞 (eqb a one) * (natEq z - natEq o)

theorem correction_reflect (e : PTm n) (hN : Γ ⊢[PRAAx] le one N) (ha : Γ ⊢[PRAAx] le a N) :
    Γ ⊢[PRAAx] ZT.eq (correction N e (monus N a)) (sign e * correction N e a) := by
  have h : Γ ⊢[PRAAx] monus N a + a ≐ pred N + one := by
    ipra_lc natEq (Common.pos_of_one_le hN) - natEq (eq_add_of_le ha)
  ipra_lc ZT.toZ_eq (correction_eq (Γ := Γ) N e (monus N a)) -
    ZT.toZ Γ (sign e) * ZT.toZ_eq (correction_eq (Γ := Γ) N e a) +
    ZT.toZ Γ (sign e) * natEq (eqb_cross h) + natEq (eqb_cross (h.eqTrans (add_comm _ _))) -
    𝔞 (eqb a one) * ZT.toZ_eq (sign_sq (Γ := Γ) e)

theorem signed_g_reflect (e : PTm n) (hN : Γ ⊢[PRAAx] le one N) (ha : Γ ⊢[PRAAx] le a N) :
    Γ ⊢[PRAAx] ZT.eq (sign e * g N e (monus N a)) (correction N e a - beta N (succ e) a) := by
  ipra_zlc [g] ZT.toZ Γ (sign e) * (reflection e ha + correction_reflect e hN ha) +
    ZT.toZ Γ (sign e) * ZT.toZ Γ (beta N (succ e) a) * sign_succ (Γ := Γ) e +
    ZT.toZ Γ (correction N e a - beta N (succ e) a) * sign_sq (Γ := Γ) e

theorem g_sub_reflect (e : PTm n) (hN : Γ ⊢[PRAAx] le one N) (ha : Γ ⊢[PRAAx] le a N) :
    Γ ⊢[PRAAx] ZT.eq (g N e a - sign e * g N e (monus N a))
      (ZT.ofNat two * beta N (succ e) a) := by
  ipra_zlc [g] -signed_g_reflect e hN ha

theorem g_add_reflect (e : PTm n) (hN : Γ ⊢[PRAAx] le one N) (ha : Γ ⊢[PRAAx] le a N) :
    Γ ⊢[PRAAx] ZT.eq (g N e a + sign e * g N e (monus N a))
      (ZT.ofNat two * correction N e a) := by
  ipra_zlc [g] signed_g_reflect e hN ha

#print axioms correction_eq
#print axioms correction_reflect
#print axioms signed_g_reflect
#print axioms g_sub_reflect
#print axioms g_add_reflect

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix
