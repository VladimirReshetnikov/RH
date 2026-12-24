import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiUnitTransfer
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiOrderVanish
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.SignedSumReduction

/-! # Passing from sums on the full unit group to bounded order tests

The rows x and y need only agree up to the specified twist on units
of the full modulus. The same row x serves all translations. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.IntOrder (zabs subst_zabs)
open SignedUnitPermutation (dvd_sum_of_congr unitPart)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N p : PTm n}

def unitZeros (x : ZB) (N m c w : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift (two*N)) ⟶ (gcd (var 0) (Syn.shift (N*m)) ≐ one) ⟶
    dvd (Syn.shift m) (zabs (translatedUnitSum x (var 0) (Syn.shift (N*m)) (Syn.shift c) (Syn.shift w))))
ipra_subst unitZeros [↓Gcd.subst_gcd,dvd,rem,subst_ap2,subst_zabs,subst_translatedUnitSum]

theorem order_of_unit (x y : ZB) (t c e w z k : PTm n)
    (hn : Γ ⊢[PRAAx] le one N) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] twistAgreement x y N (pw p k) e w z)
    (zero : Γ ⊢[PRAAx] dvd (pw p k) (zabs (translatedUnitSum x t (N*pw p k) c w))) :
    Γ ⊢[PRAAx] dvd (pw p k) (zabs (orderSum (unitPart y) t N (pw p k) c e p (pairT N z))) := by
  ipra_cases (zero_or_succ k) as [init,next] with [hn,hp,h,zero]
  · exact dvd_congr_left ((congrAp2 powF init (.eqRefl _)).eqTrans (pw_zero _)).eqSymm
      (dvd_of_multiple (one_mul _).eqSymm)
  · have hm := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
    have div : _ ⊢[PRAAx] dvd p (pw p k) := dvd_of_multiple
      ((congrAp2 powF next (.eqRefl p)).eqTrans ((pw_succ _ _).eqTrans (mul_comm _ _)))
    refine dvd_sum_of_congr (orderRows (unitPart y)) (unitRow x)
      (orderData t N (pw p k) c e p (pairT N z)) (unitArgs t (N*pw p k) c w)
      (Common.one_le_mul _ _ hn hm) hm ?_ zero
    ipra_enter [hu] with [hp,div,h] using [Fermat.subst_prime,subst_twistAgreement,
      subst_orderData,subst_unitArgs,subst_pairT,dvd,rem,pw,subst_ap2]
    exact order_unit_congr x y _ _ _ _ _ hp div hu h

theorem orders_of_units (x y : ZB) (c e w z k : PTm n)
    (hn : Γ ⊢[PRAAx] le one N) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] twistAgreement x y N (pw p k) e w z)
    (all : Γ ⊢[PRAAx] unitZeros x N (pw p k) c w) :
    Γ ⊢[PRAAx] orderZeros (unitPart y) N (pw p k) c e p (pairT N z) := by
  unfold orderZeros
  ipra_enter [ht,ut] with [hn,hp,h,all] using [Fermat.subst_prime,subst_twistAgreement,
    subst_pairT,subst_unitZeros,↓Gcd.subst_gcd,pw,subst_ap2]
  refine order_of_unit x y _ _ _ _ _ _ hn hp h ?_
  unfold unitZeros at all
  ipra_elim all at (var 0) with [ht,ut] using [↓Gcd.subst_gcd,dvd,rem,subst_ap2,↓subst_zabs,subst_translatedUnitSum]

#print axioms subst_unitZeros
#print axioms order_of_unit
#print axioms orders_of_units

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
