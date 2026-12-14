import IPRADerivations.Algebra.FiniteSeries.SeedProjection
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerInverse
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PowerRecovery

/-! # Recover averaging data from the prime and square residue tests

The same lifted symmetry can be used for selecting the coordinate
and for the logarithmic twist. The order p^e − 1 is a unit at
every positive p-power precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open ModularArithmetic (primePowerInverse subst_primePowerInverse prime_power_inverse prime_not_dvd_pred_power)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def orbitSeed (p k F R S Z m : PTm n) :=
  let q := pw p k
  le one m ⋏ separatedPowers q F R S Z m ⋏ rem (primePowerInverse p k m * m) q ≐ one
omit [Coefficients] in
ipra_subst orbitSeed [subst_separatedPowers,subst_primePowerInverse,pw,rem]

variable [ModularCoefficients]

theorem orbit_seed (p k F R S Z e m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (he : Γ ⊢[PRAAx] le one e) (size : Γ ⊢[PRAAx] succ m ≐ pw p e)
    (period : Γ ⊢[PRAAx] coeffPower (pw p k) F R S Z (pred (pw p e)) ≐ coeffUnit (pw p k) F R S)
    (gen : Γ ⊢[PRAAx] primitiveResidue p k F R S Z (pred (pw p e))) :
    Γ ⊢[PRAAx] orbitSeed p k F R S Z m := by
  have hm := succ_inj (size.eqTrans (Euler.N_pos (le_trans hp.andE₁ (le_base_pw he))))
  ipra_rw [hm] using [subst_orbitSeed]
  exact .andI (character_order_pos _ _ hp.andE₁ he)
    (.andI (separated_powers_of_errors _ _ _ _ _ _ _ hp.andE₁ hk hF hR period gen)
      (prime_power_inverse _ _ _ hp hk (prime_not_dvd_pred_power _ _ hp he)))

theorem prime_orbit_seed (p k F R S a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (ha : Γ ⊢[PRAAx] neg (dvd p a))
    (gen : Γ ⊢[PRAAx] primitiveResidue p k F R S (primeLift p k F R S a) (pred (pw p one))) :
    Γ ⊢[PRAAx] orbitSeed p k F R S (primeLift p k F R S a) (monus p one) := by
  have size : Γ ⊢[PRAAx] succ (monus p one) ≐ pw p one := by
    refine Prf.eqTrans ?_ (pw_one p).eqSymm
    exact (show Γ ⊢[PRAAx] succ (monus p one) ≐ one + monus p one by ipra_ring).eqTrans
      (eq_add_of_le (le_trans Common.one_le_two hp.andE₁)).eqSymm
  exact orbit_seed _ _ _ _ _ _ _ _ hp hk hF hR (le_refl _) size
    (prime_lift_period _ _ _ _ _ _ _ hp hk hF hR ha) gen

theorem square_orbit_seed (p k F R S Z g V m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (size : Γ ⊢[PRAAx] succ m ≐ p*p)
    (hg : Γ ⊢[PRAAx] neg (dvd p g)) (seed : Γ ⊢[PRAAx] inverseNormResidue p k F R S Z g V)
    (gen : Γ ⊢[PRAAx] primitiveResidue p k F R S (coeffLift p k F R S Z) (pred (pw p two))) :
    Γ ⊢[PRAAx] orbitSeed p k F R S (coeffLift p k F R S Z) m :=
  orbit_seed _ _ _ _ _ _ _ _ hp hk hF hR Common.one_le_two (size.eqTrans (Common.pw_two p).eqSymm)
    (coeff_lift_square_period _ _ _ _ _ _ _ _ hp hk hF hR hg seed) gen

#print axioms orbit_seed
#print axioms prime_orbit_seed
#print axioms square_orbit_seed

end LeanProofs.IPRA.Algebra.FiniteSeries
