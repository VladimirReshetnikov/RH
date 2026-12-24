import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiMomentPrimePowers

/-! # A uniform annihilator for scaled integral floor moments

Write X for the twist factor and c for the chosen multiplier. Suppose
the signed array y is supported on units, y(1) = 2(c^e−1)u and
y(−1) = −(−1)^e y(1). If every floor moment vanishes modulo p^k,
then 8X²u vanishes modulo p^k. The factor is independent of p and k.
Obtaining such moment equations from reciprocity is a separate step. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.Combinatorics.BinomialLinear (sign sign_sq)
open LeanProofs.IPRA.IntOrder (zabs zabs_scale zabs_congr)
open SignedUnitPermutation (supported)
open NewtonUnitMatrix (twistFactor subst_twistFactor)
open VoronoiFactors (A multiplier multiplier_spec)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N c e p m : PTm n} {u : ZT n}

def annihilator (N e : PTm n) := num 8 * twistFactor N e * twistFactor N e
ipra_subst annihilator [subst_twistFactor]

private theorem scaled_test (y : ZB) (z : PTm n)
    (scaleAtOne : Γ ⊢[PRAAx] ZT.eq (y.val one z)
      (ZT.ofNat (two * monus (pw c e) one) * u))
    (parity : Γ ⊢[PRAAx] ZT.eq (y.val (monus N one) z) (-(sign e * y.val one z))) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (amplitude N c e) * test y N e z)
      (ZT.ofNat (num 8 * A c e * twistFactor N e) * u) := by
  ipra_zlc [test,amplitude,A,difference] 𝔞 (amplitude N c e) *
    (2 * scaleAtOne - ZT.toZ Γ (sign e) * parity +
      ZT.toZ Γ (y.val one z) * sign_sq (Γ := Γ) e)

theorem extend_scale
    (ha : Γ ⊢[PRAAx] dvd (A c e) (twistFactor N e))
    (h : Γ ⊢[PRAAx] dvd m (zabs (ZT.ofNat (num 8 * A c e * twistFactor N e) * u))) :
    Γ ⊢[PRAAx] dvd m (zabs (ZT.ofNat (annihilator N e) * u)) := by
  have step := dvd_mul_pair (dvd_mul_pair (dvd_refl (num 8)) ha) (dvd_refl (twistFactor N e))
  exact dvd_congr (zabs_scale _ _).eqSymm
    (dvd_trans_all (dvd_congr (zabs_scale _ _) h) (dvd_mul_pair step (dvd_refl _)))

theorem annihilation (y : ZB) (z k : PTm n)
    (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e)
    (hp : Γ ⊢[PRAAx] prime p)
    (support : Γ ⊢[PRAAx] supported y N z)
    (scaleAtOne : Γ ⊢[PRAAx] ZT.eq (y.val one z)
      (ZT.ofNat (two * monus (pw (multiplier N p) e) one) * u))
    (parity : Γ ⊢[PRAAx] ZT.eq (y.val (monus N one) z) (-(sign e * y.val one z)))
    (h : Γ ⊢[PRAAx] vanishes y N (pw p k) (multiplier N p) e p z) :
    Γ ⊢[PRAAx] dvd (pw p k) (zabs (ZT.ofNat (annihilator N e) * u)) := by
  have spec := multiplier_spec e (le_trans (by ipra_le 5) large) hp
  have forced := prime_power_vanishing y z k support large he hp spec.andE₂.andE₁
    (le_trans Common.one_le_two spec.andE₁) spec.andE₂.andE₂.andE₁ h
  exact extend_scale spec.andE₂.andE₂.andE₂
    (dvd_congr (zabs_congr (ZT.toZ_eq (scaled_test y z scaleAtOne parity))) forced)

#print axioms subst_annihilator
#print axioms extend_scale
#print axioms annihilation

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
