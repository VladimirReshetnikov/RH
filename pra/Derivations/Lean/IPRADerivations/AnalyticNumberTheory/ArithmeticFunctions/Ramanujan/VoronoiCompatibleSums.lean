import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiTwistEndpoints
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiUnitAnnihilator

/-! # Annihilation using only the full array

An odd array on the full unit group with compatible weights has a
descended twist. The sign at the negative unit gives precisely the
parity of that twist. There is no choice of a second input array. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.IntOrder (zabs zabs_congr)
open LeanProofs.IPRA.Combinatorics.BinomialLinear (sign)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedDivisibility (dvd_signed_mul dvd_zabs_add)
open ModularArithmetic (twistCompatible descended descentData)
open VoronoiFactors (multiplier)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N e p m : PTm n} {u : ZT n}

theorem parity_of_twist (x y : ZB) (e w z : PTm n)
    (hn : Γ ⊢[PRAAx] le two N) (hm : Γ ⊢[PRAAx] le one m)
    (agree : Γ ⊢[PRAAx] twistAgreement x y N m e w z)
    (odd : Γ ⊢[PRAAx] dvd m (zabs (x.val (monus (N*m) one) w + x.val one w))) :
    Γ ⊢[PRAAx] dvd m (zabs (y.val (monus N one) z + sign e * y.val one z)) := by
  have pos := Common.pos_of_one_le hm
  refine dvd_congr (zabs_congr ?_) (dvd_zabs_add pos (twist_at_minus_one x y e w z hn hm agree)
    (dvd_signed_mul m _ (sign e) hm (dvd_zabs_add pos odd (twist_at_one x y e w z hn hm agree))))
  ipra_lc

theorem compatible_annihilation (x : ZB) (w k : PTm n)
    (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e)
    (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] twistCompatible x N (pw p k) e w)
    (scale : Γ ⊢[PRAAx] dvd (pw p k) (zabs (x.val one w -
      ZT.ofNat (two * monus (pw (multiplier N p) e) one) * u)))
    (odd : Γ ⊢[PRAAx] dvd (pw p k) (zabs (x.val (monus (N*pw p k) one) w + x.val one w)))
    (all : Γ ⊢[PRAAx] unitZeros x N (pw p k) (multiplier N p) w) :
    Γ ⊢[PRAAx] dvd (pw p k) (zabs (ZT.ofNat (annihilator N e) * u)) := by
  have hn : Γ ⊢[PRAAx] le two N := le_trans (by ipra_le 4) large
  have hm := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  have agree := descended_agreement x e w k hn hp h
  refine unit_annihilation x (descended x) w (descentData N (pw p k) p e w) k
    large he hp agree ?_ (parity_of_twist _ _ _ _ _ hn hm agree odd) all
  refine dvd_congr (zabs_congr ?_) (dvd_zabs_add (Common.pos_of_one_le hm)
    (twist_at_one _ _ _ _ _ hn hm agree) scale)
  ipra_lc

#print axioms parity_of_twist
#print axioms compatible_annihilation

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
