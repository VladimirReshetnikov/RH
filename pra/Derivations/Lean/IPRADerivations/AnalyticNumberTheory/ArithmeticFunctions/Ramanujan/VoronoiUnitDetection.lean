import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiUnitOrders
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiOrderDetection

/-! # Detecting a nonzero sum over the full unit group

The base array only needs its two normalized values. A twist congruence
on the full units then gives a nonzero translated sum of the original
coefficients, with a translation index strictly below the base modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.Combinatorics.BinomialLinear (sign)
open LeanProofs.IPRA.IntOrder (zabs subst_zabs)
open SignedUnitPermutation (unitPart unmask_one unmask_minus_one unit_part_supported)
open NewtonUnitMatrix (twistFactor)
open Primes (prime)
open Valuation (val)
open ValuationCongruence (cutoff)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N e p : PTm n}

def unitDetects (x : ZB) (N m c w : PTm n) :=
  Fm.ex (lt (var 0) (Syn.shift N) ⋏ (gcd (var 0) (Syn.shift (N*m)) ≐ one) ⋏
    neg (dvd (Syn.shift m) (zabs (translatedUnitSum x (var 0) (Syn.shift (N*m))
      (Syn.shift c) (Syn.shift w)))))
ipra_subst unitDetects [↓Gcd.subst_gcd,dvd,rem,subst_ap2,subst_zabs,subst_translatedUnitSum]

theorem unit_survives (x y : ZB) (c e w z k : PTm n)
    (hn : Γ ⊢[PRAAx] le one N) (hp : Γ ⊢[PRAAx] prime p)
    (agree : Γ ⊢[PRAAx] twistAgreement x y N (pw p k) e w z)
    (hit : Γ ⊢[PRAAx] detects (unitPart y) N (pw p k) c e p (pairT N z)) :
    Γ ⊢[PRAAx] unitDetects x N (pw p k) c w := by
  unfold detects at hit
  ipra_obtain ⟨ht,ut,nonzero⟩ := hit with [hn,hp,agree] using
    [subst_unitDetects,subst_twistAgreement,subst_pairT,Fermat.subst_prime,↓Gcd.subst_gcd,pw,subst_ap2]
  unfold unitDetects
  ipra_witness (var 0) using [subst_lt,subst_neg,↓Gcd.subst_gcd,dvd,rem,subst_ap2,
    ↓subst_zabs,subst_translatedUnitSum]
  refine .andI ht (.andI ut (.impI (nonzero.wk.impE ?_)))
  exact order_of_unit x y _ _ _ _ _ _ hn.wk hp.wk agree.wk .hyp0

theorem unit_detection (x y : ZB) (w z : PTm n)
    (norm : Γ ⊢[PRAAx] ZT.eq (y.val one z) (ZT.ofNat one))
    (parity : Γ ⊢[PRAAx] ZT.eq (y.val (monus N one) z) (-(sign e)))
    (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e)
    (hp : Γ ⊢[PRAAx] prime p) (big : Γ ⊢[PRAAx] lt (N+e+num 3) p)
    (agree : Γ ⊢[PRAAx] twistAgreement x y N (cutoff p (twistFactor N e)) e w z) :
    Γ ⊢[PRAAx] unitDetects x N (cutoff p (twistFactor N e)) (primitiveMultiplier N p) w := by
  have hn : Γ ⊢[PRAAx] le two N := le_trans (by ipra_le 4) large
  refine unit_survives x y _ e w z (succ (val p (twistFactor N e))) (le_trans Common.one_le_two hn)
    hp agree (order_detection _ _ (unit_part_supported y N z) ?_ ?_ large he hp big)
  · ipra_zlc unmask_one y z hn + norm
  · ipra_zlc unmask_minus_one y z hn + parity

#print axioms subst_unitDetects
#print axioms unit_survives
#print axioms unit_detection

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
