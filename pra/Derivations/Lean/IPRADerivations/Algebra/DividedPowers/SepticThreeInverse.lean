import IPRADerivations.Algebra.DividedPowers.SepticThreeInteger
import IPRADerivations.Algebra.DividedPowers.ConstantPowerTest
import IPRADerivations.Algebra.FiniteSeries.ScalarRootInverse

/-! # The fourth root of 28 is a unit at every positive precision above three

Use a one-row table to read the fourth power. The inverse is the cube
of the lifted root divided by 28. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (primePowerInverse)
open LeanProofs.IPRA.Foundations.NumeralPrimes (prime_num not_dvd_num)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.PTm (num)
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem septic_three_fourth_power (k F R S : PTm n)
    (hk : Γ ⊢[PRAAx] le one k) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw (num 3) k) F)) :
    let q := pw (num 3) k
    let z := septicThreeFourth q F R S (primePowerInverse (num 3) k (num 32)) k
    Γ ⊢[PRAAx] coeffPower q F R S z (num 4) ≐ coeffScale q F (num 28) (coeffUnit q F R S) := by
  intro q z
  have hp : Γ ⊢[PRAAx] prime (num 3 : PTm n) := prime_num 3 1 (by decide) (by decide) (by decide)
  let c : TableContext Γ := ⟨q,F,R,S,one,le_trans hp.andE₁ (le_base_pw hk),hF,hR⟩
  exact constant_power_natural c z 4 28 (le_refl one) (septic_three_scale c k rfl hk).1

def septicThreeInverse (k F R S : PTm n) :=
  let q := pw (num 3) k
  let z := septicThreeFourth q F R S (primePowerInverse (num 3) k (num 32)) k
  coeffScale q F (primePowerInverse (num 3) k (num 28)) (coeffPower q F R S z (num 3))

theorem septic_three_inverse (k F R S : PTm n)
    (hk : Γ ⊢[PRAAx] le one k) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw (num 3) k) F)) :
    let q := pw (num 3) k
    let z := septicThreeFourth q F R S (primePowerInverse (num 3) k (num 32)) k
    Γ ⊢[PRAAx] coeffMul q F R S (septicThreeInverse k F R S) z ≐ coeffUnit q F R S := by
  have hp : Γ ⊢[PRAAx] prime (num 3 : PTm n) := prime_num 3 1 (by decide) (by decide) (by decide)
  exact prime_power_root_inverse _ _ _ _ _ _ (num 3) (num 28) hp hk hF hR
    (septic_three_fourth_power k F R S hk hF hR)
    (.impI (not_dvd_num 28 3 (by decide) (by decide) (.eqRefl _) .hyp0))

#print axioms septic_three_fourth_power
#print axioms septic_three_inverse

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
