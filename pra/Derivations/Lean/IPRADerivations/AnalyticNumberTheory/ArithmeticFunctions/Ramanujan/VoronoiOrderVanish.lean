import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiOrderMoment
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiMomentRecurrence
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimeLiftBounds

/-! # A bounded range of translations suffices

Each unit modulo N has a representative below 2N coprime to every
power of p. Thus even when the full level is large we only need
order sums at translations below 2N. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.IntOrder (zabs subst_zabs)
open ModularArithmetic (primeLift prime_lift prime_lift_lt)
open SignedUnitPermutation (moment zeroMoments)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {s N m c e p k : PTm n}

def orderZeros (y : ZB) (N m c e p z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift (two*N)) ⟶ (gcd (var 0) (Syn.shift (N*m)) ≐ one) ⟶
    dvd (Syn.shift m) (zabs (orderSum y (var 0) (Syn.shift N) (Syn.shift m)
      (Syn.shift c) (Syn.shift e) (Syn.shift p) (Syn.shift z))))
ipra_subst orderZeros [↓Gcd.subst_gcd,dvd,rem,subst_ap2,subst_zabs,subst_orderSum]

theorem at_order_lift (y : ZB) (c e z k : PTm n)
    (hn : Γ ⊢[PRAAx] le two N) (hp : Γ ⊢[PRAAx] prime p)
    (hs : Γ ⊢[PRAAx] lt s N) (us : Γ ⊢[PRAAx] gcd s N ≐ one)
    (h : Γ ⊢[PRAAx] orderZeros y N (pw p k) c e p z) :
    Γ ⊢[PRAAx] dvd (pw p k) (zabs (moment diffRows y N (unitData N (pw p k) c e p) z s)) := by
  ipra_cases (zero_or_succ k) as [zeroK,next] with [hn,hp,hs,us,h]
  · exact dvd_congr_left ((congrAp2 powF zeroK (.eqRefl _)).eqTrans (pw_zero _)).eqSymm
      (dvd_of_multiple (one_mul _).eqSymm)
  · have div : _ ⊢[PRAAx] dvd p (pw p k) := dvd_of_multiple
      ((congrAp2 powF next (.eqRefl p)).eqTrans ((pw_succ _ _).eqTrans (mul_comm _ _)))
    have lift := prime_lift k hn hp us
    unfold orderZeros at h
    ipra_specialize h at (primeLift s N p) as step using
      [↓Gcd.subst_gcd,dvd,rem,subst_ap2,subst_zabs,subst_orderSum]
    exact moment_of_order y c e z hn (pw_one_le (le_trans Common.one_le_two hp.andE₁) k)
      us lift.andE₁ lift.andE₂.andE₁ div lift.andE₂.andE₂
      ((step.impE (prime_lift_lt p hs)).impE lift.andE₂.andE₂)

theorem vanishes_of_orders (y : ZB) (z k : PTm n)
    (hn : Γ ⊢[PRAAx] le two N) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] orderZeros y N (pw p k) c e p z) :
    Γ ⊢[PRAAx] vanishes y N (pw p k) c e p z := by
  unfold vanishes zeroMoments
  ipra_enter [hs,us] with [hn,hp,h] using
    [↓Gcd.subst_gcd,Fermat.subst_prime,subst_orderZeros,subst_unitData,pw,subst_ap2]
  exact at_order_lift y _ _ _ _ hn hp hs us h

#print axioms subst_orderZeros
#print axioms at_order_lift
#print axioms vanishes_of_orders

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
