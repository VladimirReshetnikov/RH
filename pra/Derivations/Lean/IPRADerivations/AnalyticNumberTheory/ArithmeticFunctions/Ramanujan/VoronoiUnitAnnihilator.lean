import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiUnitOrders
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiScaleCongruence

/-! # Annihilation from the unit sums at one level

Use the values x on the full unit group and a base array y with the
stated twist, scale and parity modulo p^k. Values away from the units
are arbitrary. Vanishing of the translated unit sums for t below 2N
forces the uniform multiple 8X²u to vanish at that same precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.Combinatorics.BinomialLinear (sign)
open LeanProofs.IPRA.IntOrder (zabs zabs_congr)
open SignedUnitPermutation (unitPart unmask_one unmask_minus_one unit_part_supported)
open VoronoiFactors (multiplier)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N e p : PTm n} {u : ZT n}

theorem unit_annihilation (x y : ZB) (w z k : PTm n)
    (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e)
    (hp : Γ ⊢[PRAAx] prime p)
    (agree : Γ ⊢[PRAAx] twistAgreement x y N (pw p k) e w z)
    (scale : Γ ⊢[PRAAx] dvd (pw p k) (zabs (y.val one z -
      ZT.ofNat (two * monus (pw (multiplier N p) e) one) * u)))
    (parity : Γ ⊢[PRAAx] dvd (pw p k) (zabs (y.val (monus N one) z + sign e * y.val one z)))
    (all : Γ ⊢[PRAAx] unitZeros x N (pw p k) (multiplier N p) w) :
    Γ ⊢[PRAAx] dvd (pw p k) (zabs (ZT.ofNat (annihilator N e) * u)) := by
  have hn : Γ ⊢[PRAAx] le two N := le_trans (by ipra_le 4) large
  have orders := orders_of_units x y _ e w z k (le_trans Common.one_le_two hn) hp agree all
  have hi := ZT.toZ_eq (unmask_one y z hn)
  refine annihilation_congr (unitPart y) (pairT N z) k large he hp (unit_part_supported y N z)
    (dvd_congr (zabs_congr ?_) scale) (dvd_congr (zabs_congr ?_) parity)
    (vanishes_of_orders _ _ k hn hp orders)
  · ipra_lc -hi
  · ipra_lc -ZT.toZ_eq (unmask_minus_one y z hn) - ZT.toZ Γ (sign e) * hi

#print axioms unit_annihilation

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
