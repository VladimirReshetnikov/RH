import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiUnitTransfer
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.NegativeUnitPower
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.SignedPowerDescent

/-! # The two special values after descending a power twist

At 1 the descended value is unchanged modulo m. At −1 it is
multiplied by the sign of the power. Both conclusions use only
the twist relation on the original unit group. -/

set_option autoImplicit false
set_option maxHeartbeats 1180000
set_option maxRecDepth 16500

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.IntOrder (zabs zabs_congr subst_zabs)
open LeanProofs.IPRA.Combinatorics.BinomialLinear (sign)
open ModularArithmetic (negative_unit negative_unit_cancel descentData descended twistCompatible
  subst_twistCompatible subst_descentData twist_descent)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {u N m p : PTm n}

theorem descended_agreement (x : ZB) (e w k : PTm n)
    (hn : Γ ⊢[PRAAx] le two N) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] twistCompatible x N (pw p k) e w) :
    Γ ⊢[PRAAx] twistAgreement x (descended x) N (pw p k) e w (descentData N (pw p k) p e w) := by
  unfold twistAgreement
  ipra_enter [hu,uu] with [hn,hp,h] using [subst_descentData,Fermat.subst_prime,
    ↓Gcd.subst_gcd,pw,subst_ap2,subst_twistCompatible]
  exact twist_descent x _ _ _ hn hp h hu uu

theorem twist_at (x y : ZB) (e w z : PTm n)
    (agree : Γ ⊢[PRAAx] twistAgreement x y N m e w z)
    (hu : Γ ⊢[PRAAx] lt u (N*m)) (uu : Γ ⊢[PRAAx] gcd u (N*m) ≐ one) :
    Γ ⊢[PRAAx] dvd m (zabs (ZT.ofNat (pw u e) * y.val (rem u N) z - x.val u w)) := by
  unfold twistAgreement at agree
  ipra_elim agree at u with [hu,uu] using [↓Gcd.subst_gcd,dvd,rem,pw,subst_ap2,↓subst_zabs,
    ZT.subst_sub,ZT.subst_mul,ZT.subst_ofNat,ZB.subst_val]

theorem twist_at_one (x y : ZB) (e w z : PTm n)
    (hn : Γ ⊢[PRAAx] le two N) (hm : Γ ⊢[PRAAx] le one m)
    (agree : Γ ⊢[PRAAx] twistAgreement x y N m e w z) :
    Γ ⊢[PRAAx] dvd m (zabs (y.val one z - x.val one w)) := by
  have top : Γ ⊢[PRAAx] le two (N*m) := by ipra_le sl hn + 𝔞 N * sl hm
  have h := twist_at x y e w z agree top (Gcd.coprime_of_rem_one (Euler.rem_small top top))
  refine dvd_congr (zabs_congr ?_) h
  ipra_lc ZT.toZ Γ (y.val (rem one N) z) * natEq (pw_base_one (Γ := Γ) e) +
    ZB.toZ_val_congr y (Euler.rem_small hn hn) (.eqRefl z)

theorem twist_at_minus_one (x y : ZB) (e w z : PTm n)
    (hn : Γ ⊢[PRAAx] le two N) (hm : Γ ⊢[PRAAx] le one m)
    (agree : Γ ⊢[PRAAx] twistAgreement x y N m e w z) :
    Γ ⊢[PRAAx] dvd m (zabs (y.val (monus N one) z - sign e * x.val (monus (N*m) one) w)) := by
  have unit := negative_unit hn hm
  have h := twist_at x y e w z agree unit.andE₁ unit.andE₂.andE₁
  refine dvd_congr (zabs_congr ?_) (negative_unit_cancel hn hm h)
  ipra_lc ZB.toZ_val_congr y unit.andE₂.andE₂ (.eqRefl z)

#print axioms descended_agreement
#print axioms twist_at
#print axioms twist_at_one
#print axioms twist_at_minus_one

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
