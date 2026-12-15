import IPRADerivations.Algebra.DividedPowers.CurveIntegerRescale
import IPRADerivations.Algebra.DividedPowers.SepticThreeCurve
import IPRADerivations.Algebra.DividedPowers.SepticThreeTransport
import IPRADerivations.Algebra.FiniteSeries.ScalarNilpotence

/-! # A single integer theta recurrence at every precision above three

The lift gives z² = −2K and K² = 7. Rescaling by z changes the
forcing to 56, the linear coefficient to −42, and the numerator
of the quadratic correction to 6. The last equality is proved
without cancelling three. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
  (primePowerInverse prime_power_inverse odd_power)
open LeanProofs.IPRA.Foundations.NumeralPrimes (prime_num not_dvd_num)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.PTm (num)
open Coefficients

variable {n : ℕ} {Γ : List (Fm PTm n)}

def septicLinear : PTm n := pairT zero (num 42)
ipra_subst septicLinear [num]

variable [Coefficients] [ModularCoefficients] (c : TableContext Γ)

theorem septic_linear_value :
    constantTable c (pairImage c.q c.F c.R c.S septicLinear) = -42 := by
  unfold septicLinear
  rw [pair_image_value,show (zero : PTm n) = num 0 from rfl,table_scalar_num,table_scalar_num]
  norm_num

theorem septic_three_scale (k : PTm n)
    (hq : c.q = pw (num 3) k) (hk : Γ ⊢[PRAAx] le one k) :
    let j := primePowerInverse (num 3) k (num 32)
    let K := septicThreeRadical c.q c.F c.R c.S j k
    let z := constantTable c (septicThreeFourth c.q c.F c.R c.S j k)
    let h := septicThreeWeight c.q c.F c.R c.S K k
    z ^ 4 = 28 ∧ z ^ 2 * (3 * constantTable c K) = -42 ∧
      z ^ 2 * constantTable c h = 6 := by
  intro j K z h
  have hp : Γ ⊢[PRAAx] prime (num 3 : PTm n) := prime_num 3 1 (by decide) (by decide) (by decide)
  have odd : Γ ⊢[PRAAx] rem (num 3 : PTm n) two ≐ one :=
    (div_mod_unique (z := succ two) (q := one) (r := one) (K' := one)
      (by ipra_ring) (le_refl two)).andE₂
  have inv (b : ℕ) (hd : b % 3 ≠ 0) :
      Γ ⊢[PRAAx] rem (primePowerInverse (num 3) k (num b) * num b) c.q ≐ one := by
    rw [hq]
    exact prime_power_inverse _ _ _ hp hk
      (.impI (not_dvd_num b 3 (by decide) hd (.eqRefl _) .hyp0))
  obtain ⟨hs,hz,h4⟩ := septic_three_lifts c j k (hq ▸ odd_power _ k odd)
    (inv 32 (by decide)) (by
      rw [hq]
      exact coeff_multiple_nilpotent _ _ _ _ _ _ _ hp.andE₁ hk c.hF (hq ▸ c.hR) (le_refl _))
  let s := constantTable c (septicThreeRoot c.q c.F c.R c.S j k)
  have neg : constantTable c K = -s := of_table_const_neg c _
  have scale : z ^ 2 = 2 * s := hz
  have sq : s ^ 2 = 7 := hs
  refine ⟨h4,?_,?_⟩
  · rw [scale,neg]
    linear_combination -6 * sq
  · have w : 7 * constantTable c h = -(3 * constantTable c K) :=
      (septic_three_weight c K k hq hk).2
    rw [neg] at w
    let b := tableScalar c (primePowerInverse (num 3) k (num 7))
    have unit : 7 * b = 1 := by
      have e := table_scalar_inverse c (num 7) _ (inv 7 (by decide))
      rw [table_scalar_num] at e
      exact e
    rw [scale]
    linear_combination 2 * s * b * w + 6 * b * sq + (6 - 2 * s * constantTable c h) * unit

/-- The entire rescaled uncorrected column is the reduction of a fixed
integer history. The quadratic correction scales at the same time. -/
theorem septic_three_integer (k a : PTm n)
    (hq : c.q = pw (num 3) k) (hk : Γ ⊢[PRAAx] le one k)
    (ha : constantTable c a ^ 2 = 3 * constantTable c
      (septicThreeRadical c.q c.F c.R c.S (primePowerInverse (num 3) k (num 32)) k)) :
    let j := primePowerInverse (num 3) k (num 32)
    let K := septicThreeRadical c.q c.F c.R c.S j k
    let z := septicThreeFourth c.q c.F c.R c.S j k
    let h := septicThreeWeight c.q c.F c.R c.S K k
    let H := curveHistory c.q c.F c.R c.S a (coeffZero c.q c.F) c.N
    let d := atLength c (succ c.N)
    rescaleHom d z (ofTable d (sequence readT (succ c.N) H)) =
      ofTable d (integerColumn 56 readT c.q c.F c.R c.S c.N septicLinear) ∧
    constantTable c z ^ 2 * constantTable c h = 6 := by
  intro j K z h H d
  obtain ⟨h4,lin,weight⟩ := septic_three_scale c k hq hk
  refine ⟨curve_integer_rescale c a z 56 septicLinear ?_ ?_,weight⟩
  · change constantTable c z ^ 4 = 28 at h4
    rw [h4]
    norm_num
  · rw [ha,septic_linear_value]
    exact lin

#print axioms septic_three_integer
#print axioms septic_linear_value
#print axioms septic_three_scale

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
