import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiCompatibleSums
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiModularTest
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiUnitDetection

/-! # Detecting a compatible array without choosing base coefficients

At a large prime, the two endpoint relations only need to hold
modulo p. Compatibility at the higher precision is sufficient for
the full unit sum to survive at that precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1540000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.IntOrder (zabs zabs_congr)
open LeanProofs.IPRA.Combinatorics.BinomialLinear (sign)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedDivisibility (dvd_signed_mul dvd_zabs_add)
open ModularArithmetic (twistCompatible descended descentData)
open SignedUnitPermutation (unitPart unit_part_supported)
open NewtonUnitMatrix (twistFactor)
open Primes (prime)
open Valuation (val)
open ValuationCongruence (cutoff)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N e p m : PTm n}

private theorem first_level (x y : ZB) (e w z : PTm n)
    (hn : Γ ⊢[PRAAx] le two N) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (div : Γ ⊢[PRAAx] dvd p m)
    (agree : Γ ⊢[PRAAx] twistAgreement x y N m e w z)
    (norm : Γ ⊢[PRAAx] dvd p (zabs (x.val one w - ZT.ofNat one)))
    (odd : Γ ⊢[PRAAx] dvd p (zabs (x.val (monus (N*m) one) w + x.val one w))) :
    Γ ⊢[PRAAx] dvd p (zabs (y.val one z - ZT.ofNat one)) ⋏
      dvd p (zabs (y.val (monus N one) z + sign e * y.val one z)) := by
  have pos := Common.pos_of_two_le hp.andE₁
  have hi := dvd_trans_all div (twist_at_one x y e w z hn hm agree)
  have lo := dvd_trans_all div (twist_at_minus_one x y e w z hn hm agree)
  refine .andI (dvd_congr (zabs_congr ?_) (dvd_zabs_add pos hi norm)) ?_
  · ipra_lc
  · refine dvd_congr (zabs_congr ?_) (dvd_zabs_add pos lo (dvd_signed_mul p _ (sign e)
      (le_trans Common.one_le_two hp.andE₁) (dvd_zabs_add pos odd hi)))
    ipra_lc

theorem compatible_detection (x : ZB) (w : PTm n)
    (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e)
    (hp : Γ ⊢[PRAAx] prime p) (big : Γ ⊢[PRAAx] lt (N+e+num 3) p) :
    let m := cutoff p (twistFactor N e)
    (Γ ⊢[PRAAx] twistCompatible x N m e w) →
    (Γ ⊢[PRAAx] dvd p (zabs (x.val one w - ZT.ofNat one))) →
    (Γ ⊢[PRAAx] dvd p (zabs (x.val (monus (N*m) one) w + x.val one w))) →
    (Γ ⊢[PRAAx] unitDetects x N m (primitiveMultiplier N p) w) := by
  intro m comp norm odd
  let k := succ (val p (twistFactor N e))
  let y := descended x
  let z := descentData N m p e w
  have hn : Γ ⊢[PRAAx] le two N := le_trans (by ipra_le 4) large
  have hm := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  have div : Γ ⊢[PRAAx] dvd p m := dvd_of_multiple ((pw_succ _ _).eqTrans (mul_comm _ _))
  have agree := descended_agreement x e w k hn hp comp
  have ends := first_level x y e w z hn hp hm div agree norm odd
  have testUnit := modular_unit_part y z hn hp big ends.andE₁ ends.andE₂
  have hit := unit_moment (unitPart y) (pairT N z) (unit_part_supported y N z)
    testUnit large he hp big
  exact unit_survives x y _ e w z k (le_trans Common.one_le_two hn) hp agree
    (detect_of_moment _ _ e _ _ hn hp
      (lt_of_le_of_lt (le_trans (le_add_right _ _) (le_add_right _ _)) big) hit)

#print axioms compatible_detection

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
