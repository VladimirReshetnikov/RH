import IPRADerivations.Algebra.DividedPowers.ScalarImaginaryUnit
import IPRADerivations.Algebra.DividedPowers.InternalTangent
import IPRADerivations.Algebra.DividedPowers.QuadraticWeightSlope
import IPRADerivations.Algebra.DividedPowers.SepticUnitExtension
import IPRADerivations.Algebra.PolynomialWords.QuadraticNumeral
import IPRADerivations.Foundations.NumeralParity

/-! # Internal symmetry at a fourth root of 63

Recover the septic coefficient z = a²/3 and the symmetry speed
α = iz in the original coefficient ring. Use the same normalized
slope for the theta shift and for the quadratic weight. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot noRoot_numeral noRoot_not_dvd)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (primePowerInverse prime_power_inverse quarter_prime_bounds not_dvd_of_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_prime num_remainder num_le)
open Coefficients
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TableRing OrdinaryRing RationalMap

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

/-- The factor K is a²/3. Retain the weight equation in coefficient codes
so it can be used at any truncation of the same algebra. -/
def septicWeightEquation (p k D R S a h : PTm n) :=
  let q := pw p k
  let L := coeffScale q D
  let K := L (primePowerInverse p k (num 3)) (coeffPower q D R S a two)
  L (num 7) h ≐ L (pred q) (L p K)
omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
ipra_subst septicWeightEquation [pw,subst_coeffScale,subst_coeffPower,
  LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.subst_primePowerInverse,num]

omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
theorem septic_denominator_linear {B : Type*} [CommRing B] (K : B) :
    (septicP (Polynomial.C K) Polynomial.X).coeff 1 = 2 * K := by
  simp only [septicP, Polynomial.coeff_add, Polynomial.coeff_mul_X_pow',
    Polynomial.coeff_mul_X, Polynomial.coeff_one]
  simp

theorem septic_internal_tests_at (p k D R S d a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (mod4 : Γ ⊢[PRAAx] rem p (num 4) ≐ one)
    (miss : Γ ⊢[PRAAx] noRoot p (num 7))
    (hk : Γ ⊢[PRAAx] le one k) (hd : Γ ⊢[PRAAx] le one d)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D)) :
    let q := pw p k
    let hq := le_trans hp.andE₁ (le_base_pw hk)
    let c : TableContext Γ := ⟨q,D,R,S,d,hq,hD,hR⟩
    let δ := (num 7 : PTm n)
    let Y := translatedCoordinate p k D R S d a
    constantTable c a ^ 4 = 63 →
      ∃ α β g t T : PTm n, FixedCoefficient c α ∧
        (Γ ⊢[PRAAx] coeffMul q D R S α α ≐ coeffScale q D (pred q) (coeffScalar q D R S δ)) ∧
        FixedCoefficient c β ∧
        (Γ ⊢[PRAAx] septicWeightEquation p k D R S a (quadraticWeight q D p β)) ∧
        (Γ ⊢[PRAAx] jetRescale q D R S (succ d) α Y ≐ evalJet q D R S d (succ d) Y g) ∧
        (Γ ⊢[PRAAx] entry T zero ≐ coeffUnit q D R S) ∧
        curveThetaTest c a (coeffZero q D) α δ t T (constantTable c (quadraticShift q D δ β)) := by
  intro q hq c δ Y root
  have bounds := quarter_prime_bounds p hp mod4
  have three := not_dvd_of_lt (num_le (a := 1) (b := 3) (by decide)) bounds.andE₂
  have seven := noRoot_not_dvd (le_trans Common.one_le_two hp.andE₁) miss
  let j := primePowerInverse p k (num 3)
  have inv : (3 : Carrier c) * tableScalar c j = 1 := by
    have h := table_scalar_inverse c _ _ (prime_power_inverse _ _ _ hp hk three)
    rw [table_scalar_num] at h
    simpa using h
  obtain ⟨sq, _, _, tangent⟩ := septic_of_fourth_root _ _ root inv
  let z := coeffScale q D j (coeffPower q D R S a two)
  have hz : constantTable c z ^ 2 = tableScalar c δ := by
    change constantTable c (coeffScale c.q c.F j (coeffPower c.q c.F c.R c.S a two)) ^ 2 = _
    rw [constant_table_scale, constant_table_power_two, sq, table_scalar_num]
    norm_num
  obtain ⟨α, fixed, speed⟩ := negative_square_code_at c hp mod4 rfl hk hd z δ hz
  refine ⟨α, ?_⟩
  have odd := bounds.andE₁
  obtain ⟨β, g, t, T, tests⟩ := internal_tangent_tests (r := 3) p k D R S d a α _ hp hq hD hR hd
    odd (prime_power_inverse _ _ _ hp hk seven) speed
    (V := septicA (Polynomial.C (tableScalar c j * constantTable c a ^ 2)) Polynomial.X)
    (P := septicP (Polynomial.C (tableScalar c j * constantTable c a ^ 2)) Polynomial.X)
    (by rw [show ((2*3+1 : ℕ) : Carrier c) = 7 by norm_num]; exact tangent)
  obtain ⟨good, value, rest⟩ := tests
  refine ⟨β, g, t, T, fixed, speed, good, ?_, rest⟩
  refine quadratic_weight_slope c p δ β z hd
    (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.odd_power p k odd) good
    ((FixedCoefficient.power c a two).scale _) ?_
  change tableScalar c δ * constantTable c β = 2 * constantTable c
    (coeffScale c.q c.F j (coeffPower c.q c.F c.R c.S a two))
  rw [constant_table_scale, constant_table_power_two, table_scalar_num]
  norm_num
  rw [table_scalar_num, septic_denominator_linear, map_mul, map_ofNat, map_mul, map_pow,
    initialMap_constant] at value
  unfold tableScalar at value
  rw [initialMap_constant] at value
  norm_num at value
  exact value

theorem septic_internal_tests {p₀ : ℕ} (hp : p₀.Prime) (mod4 : p₀ % 4 = 1)
    (ns : ¬ IsSquare (-7 : ZMod p₀)) (k D R S d a : PTm n)
    (hk : Γ ⊢[PRAAx] le one k) (hd : Γ ⊢[PRAAx] le one d)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw (num p₀) k) D)) :
    let p := (num p₀ : PTm n)
    let q := pw p k
    let hq := le_trans (num_prime hp).andE₁ (le_base_pw hk)
    let c : TableContext Γ := ⟨q,D,R,S,d,hq,hD,hR⟩
    let δ := (num 7 : PTm n)
    let Y := translatedCoordinate p k D R S d a
    constantTable c a ^ 4 = 63 →
      ∃ α β g t T : PTm n, FixedCoefficient c α ∧
        (Γ ⊢[PRAAx] coeffMul q D R S α α ≐ coeffScale q D (pred q) (coeffScalar q D R S δ)) ∧
        FixedCoefficient c β ∧
        (Γ ⊢[PRAAx] septicWeightEquation p k D R S a (quadraticWeight q D p β)) ∧
        (Γ ⊢[PRAAx] jetRescale q D R S (succ d) α Y ≐ evalJet q D R S d (succ d) Y g) ∧
        (Γ ⊢[PRAAx] entry T zero ≐ coeffUnit q D R S) ∧
        curveThetaTest c a (coeffZero q D) α δ t T (constantTable c (quadraticShift q D δ β)) := by
  intro p q hq c δ Y root
  have h4 := num_remainder (Γ := Γ) p₀ 4 (by decide)
  rw [mod4] at h4
  exact septic_internal_tests_at p k D R S d a (num_prime hp) h4
    (noRoot_numeral (c := 7) hp.pos (by simpa using ns)) hk hd hD hR root

#print axioms septic_internal_tests_at
#print axioms septic_denominator_linear
#print axioms septic_internal_tests

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
