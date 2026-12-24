import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiOrderSum
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PowerReductionProduct
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.SignedPermutationCongruence
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.SignedUnitPullback
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.UnitPrimePowerLift

/-! # Transporting a floor sum to a translated moment

Put r = tu mod Nm. The filter at r agrees with the one at u,
and the inverse translation takes its coefficient back to y(u).
The powers agree modulo m after scaling by t^e. Summation over
the permutation and regrouping by residue modulo N finish the proof. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.IntOrder (zabs zabs_congr)
open ModularArithmetic (inverseResidue subst_inverseResidue keep_under_mul weighted_power_reduction)
open SignedUnitPermutation (params subst_params pull pull_lift_at moment moment_pullback dvd_permuted_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)} {s t N p m : PTm n}

private theorem discrepancy (y : ZB) (c e z u : PTm n)
    (hn : Γ ⊢[PRAAx] le two N) (us : Γ ⊢[PRAAx] gcd s N ≐ one)
    (ht : Γ ⊢[PRAAx] rem t N ≐ rem s N)
    (ut : Γ ⊢[PRAAx] gcd t p ≐ one) (div : Γ ⊢[PRAAx] dvd p m) :
    let r := rem (t*u) (N*m)
    let a := params N (inverseResidue s N) z
    Γ ⊢[PRAAx] dvd m (zabs ((flatRows (pull y)).val r (flatData N m c e p a) -
      ZT.ofNat (pw t e) * (orderRows y).val u (orderData t N m c e p z))) := by
  intro r a
  have bit : Γ ⊢[PRAAx] keepBit p r ≐ keepBit p u :=
    congrMonus (.eqRefl one) (keep_under_mul N u ut div)
  have back := pull_lift_at y z u (m := m) hn us ht
  refine dvd_congr (zabs_congr ?_) (weighted_power_reduction N m t u e
    (ZT.ofNat (keepBit p u) * floorGap (N*m) c r * y.val (rem u N) z))
  ipra_lc [orderTerm,liftTerm,r,a] -ZT.toZ_eq (flat_at (Γ := Γ) (pull y) N m c e p a r) +
    𝔞 (pw t e) * ZT.toZ_eq (order_at (Γ := Γ) y t N m c e p z u) -
    𝔞 (pw r e) * ZT.toZ Γ (floorGap (N*m) c r) *
      (𝔞 (keepBit p r) * ZT.toZ_eq back + ZT.toZ Γ (y.val (rem u N) z) * natEq bit)

theorem moment_of_order (y : ZB) (c e z : PTm n)
    (hn : Γ ⊢[PRAAx] le two N) (hm : Γ ⊢[PRAAx] le one m)
    (us : Γ ⊢[PRAAx] gcd s N ≐ one) (ht : Γ ⊢[PRAAx] rem t N ≐ rem s N)
    (ut : Γ ⊢[PRAAx] gcd t p ≐ one) (div : Γ ⊢[PRAAx] dvd p m)
    (full : Γ ⊢[PRAAx] gcd t (N*m) ≐ one)
    (h : Γ ⊢[PRAAx] dvd m (zabs (orderSum y t N m c e p z))) :
    Γ ⊢[PRAAx] dvd m (zabs (moment diffRows y N (unitData N m c e p) z s)) := by
  let a := params N (inverseResidue s N) z
  have eq := (ZT.toZ_eq (regroup_floor (Γ := Γ) (pull y) N m c e p a)).trans
    (ZT.toZ_eq (moment_pullback diffRows y _ z hn us)).symm
  refine dvd_congr (zabs_congr eq) (dvd_permuted_sum (flatRows (pull y)) (orderRows y)
    (flatData N m c e p a) (orderData t N m c e p z) (pw t e)
    (Common.one_le_mul _ _ (le_trans Common.one_le_two hn) hm) hm full ?_ h)
  ipra_enter [_hu] with [hn,us,ht,ut,div] using [a,subst_params,subst_inverseResidue,
    subst_flatData,subst_orderData,↓Gcd.subst_gcd,dvd,pw,rem,subst_ap2]
  exact discrepancy y _ _ _ _ hn us ht ut div

#print axioms moment_of_order

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
