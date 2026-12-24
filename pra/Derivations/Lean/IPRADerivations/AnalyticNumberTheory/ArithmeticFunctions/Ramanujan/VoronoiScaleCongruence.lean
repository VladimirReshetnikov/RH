import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiMomentAnnihilator
import IPRADerivations.DiophantineNumberTheory.Divisibility.SignedSum

/-! # Annihilation with endpoint data modulo the moment modulus

The two endpoint errors correct the scaled test by a multiple of the
modulus. This retains the full precision, including at the prime two. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.Combinatorics.BinomialLinear (sign sign_sq)
open LeanProofs.IPRA.IntOrder (zabs zabs_congr)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedDivisibility (dvd_zabs_add dvd_signed_mul)
open SignedUnitPermutation (supported)
open NewtonUnitMatrix (twistFactor)
open VoronoiFactors (A multiplier multiplier_spec)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N c e p m : PTm n} {u : ZT n}

theorem scaled_test_congr (y : ZB) (z : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (scaleAtOne : Γ ⊢[PRAAx] dvd m (zabs (y.val one z -
      ZT.ofNat (two * monus (pw c e) one) * u)))
    (parity : Γ ⊢[PRAAx] dvd m (zabs (y.val (monus N one) z + sign e * y.val one z)))
    (forced : Γ ⊢[PRAAx] dvd m (zabs (ZT.ofNat (amplitude N c e) * test y N e z))) :
    Γ ⊢[PRAAx] dvd m (zabs (ZT.ofNat (num 8 * A c e * twistFactor N e) * u)) := by
  have pos := Common.pos_of_one_le hm
  have correction := dvd_zabs_add pos (dvd_signed_mul m _ (sign e) hm parity)
    (dvd_signed_mul m _ (-(ZT.ofNat two)) hm scaleAtOne)
  refine dvd_congr (zabs_congr ?_) (dvd_zabs_add pos forced
    (dvd_signed_mul m _ (ZT.ofNat (amplitude N c e)) hm correction))
  ipra_lc [test,amplitude,A,difference] 𝔞 (amplitude N c e) * ZT.toZ Γ (y.val one z) *
    ZT.toZ_eq (sign_sq (Γ := Γ) e)

theorem annihilation_congr (y : ZB) (z k : PTm n)
    (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e)
    (hp : Γ ⊢[PRAAx] prime p)
    (support : Γ ⊢[PRAAx] supported y N z)
    (scaleAtOne : Γ ⊢[PRAAx] dvd (pw p k) (zabs (y.val one z -
      ZT.ofNat (two * monus (pw (multiplier N p) e) one) * u)))
    (parity : Γ ⊢[PRAAx] dvd (pw p k) (zabs (y.val (monus N one) z + sign e * y.val one z)))
    (h : Γ ⊢[PRAAx] vanishes y N (pw p k) (multiplier N p) e p z) :
    Γ ⊢[PRAAx] dvd (pw p k) (zabs (ZT.ofNat (annihilator N e) * u)) := by
  have spec := multiplier_spec e (le_trans (by ipra_le 5) large) hp
  have forced := prime_power_vanishing y z k support large he hp spec.andE₂.andE₁
    (le_trans Common.one_le_two spec.andE₁) spec.andE₂.andE₂.andE₁ h
  exact extend_scale spec.andE₂.andE₂.andE₂
    (scaled_test_congr y z (pw_one_le (le_trans Common.one_le_two hp.andE₁) k)
      scaleAtOne parity forced)

#print axioms scaled_test_congr
#print axioms annihilation_congr

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
