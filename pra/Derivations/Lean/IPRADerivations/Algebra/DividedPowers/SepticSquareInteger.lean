import IPRADerivations.Algebra.DividedPowers.IntegerRescaleRows
import IPRADerivations.Algebra.DividedPowers.SepticSquareScale
import IPRADerivations.Algebra.DividedPowers.SepticThreeInteger
import IPRADerivations.Algebra.DividedPowers.ConstantPowerTest
import IPRADerivations.Algebra.FiniteSeries.ScalarRootInverse
import IPRADerivations.Algebra.PolynomialWords.NegativeSeven

/-! # Rescaled derivatives of the quartic curve at all positive precisions

Use the same signed recurrence as at three. Its forcing is 56 and its
linear coefficient is −42. The numerator of the quadratic exponential
is 2p and the inverse rescaling uses only the inverse of 28. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (primePowerInverse prime_not_dvd_mul quarter_prime_bounds not_dvd_of_lt)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_prime num_le num_mul)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot septic_square_conditions noRoot_not_dvd)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence)
open LeanProofs.IPRA.Analysis.FiniteExponential (signedResidue)
open LeanProofs.IPRA.PTm (num)
open TableRing Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

omit [Coefficients] [ModularCoefficients] in
theorem septic_square_unit_at (p : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (mod4 : Γ ⊢[PRAAx] rem p (num 4) ≐ one) (ns : Γ ⊢[PRAAx] noRoot p (num 7)) :
    Γ ⊢[PRAAx] neg (dvd p (num 28)) := by
  have seven := noRoot_not_dvd (le_trans Common.one_le_two hp.andE₁) ns
  have two' := not_dvd_of_lt (num_le (a := 1) (b := 2) (by decide))
    (le_of_lt (quarter_prime_bounds p hp mod4).andE₂)
  have live := prime_not_dvd_mul hp (prime_not_dvd_mul hp two' two') seven
  have eq := (congrMul (num_mul (Γ := Γ) 2 2) (.eqRefl (num 7))).eqTrans (num_mul 4 7)
  exact .impI (live.wk.impE (dvd_congr eq.eqSymm.wk .hyp0))

theorem septic_square_integer_at (p k F R S d a h : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (mod4 : Γ ⊢[PRAAx] rem p (num 4) ≐ one) (ns : Γ ⊢[PRAAx] noRoot p (num 7))
    (hk : Γ ⊢[PRAAx] le one k) (hd : Γ ⊢[PRAAx] le one d)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (weight : Γ ⊢[PRAAx] septicWeightEquation p k F R S a h) :
    let q := pw p k
    let hq := le_trans hp.andE₁ (le_base_pw hk)
    let c : TableContext Γ := ⟨q,F,R,S,d,hq,hF,hR⟩
    let T := sequence readT (succ d) (clearedCurve p k F R S a (coeffZero q F) d)
    constantTable c a ^ 4 = 63 →
    ∃ z : PTm n,
      let w := coeffScale q F (primePowerInverse p k (num 28)) (coeffPower q F R S z (num 3))
      Γ ⊢[PRAAx] coeffPower q F R S z (num 4) ≐ coeffScale q F (num 28) (coeffUnit q F R S) ⋏
        coeffMul q F R S w z ≐ coeffUnit q F R S ⋏
        weightedRows p k F R S (jetRescale q F R S (succ d) z T) (integerTheta 56 septicLinear d) d ⋏
        coeffMul q F R S (coeffPower q F R S z two) h ≐
          scalarImage q F R S (signedResidue p k (pairT (two*p) zero)) := by
  intro q hq c T root
  obtain ⟨z, _, fourth, lin, quadratic⟩ := septic_square_scale c p k a h hp mod4 ns rfl hk hd root weight
  have power := constant_power_natural c z 4 28 hd (by simpa using fourth)
  have unit := septic_square_unit_at p hp mod4 ns
  refine ⟨z, .andI power (.andI (prime_power_root_inverse _ _ _ _ _ _ (num 3) (num 28)
    hp hk hF hR power unit) (.andI ?_ ?_))⟩
  · refine integer_rescale_rows 56 p k F R S d z septicLinear (curveHistory q F R S a (coeffZero q F) d)
      hp hq hF hR (curve_integer_rescale c a z 56 septicLinear ?_ ?_)
    · rw [fourth]
      norm_num
    · rw [septic_linear_value]
      exact lin
  · refine Prf.eqTrans ?_ (signed_pair_image _ _ _ _ _ _ hp).eqSymm
    refine ((FixedCoefficient.power c z two).mul h).eq_of_constant (pair_image_fixed c _) hd ?_
    rw [constant_table_mul, constant_table_power_two, quadratic, pair_image_value, table_scalar_mul]
    change 2 * tableScalar c p = tableScalar c (num 2) * tableScalar c p - tableScalar c (num 0)
    rw [table_scalar_num c 2, table_scalar_num c 0]
    norm_num

omit [Coefficients] [ModularCoefficients] in
theorem septic_square_unit {p₀ : ℕ} (hp : p₀.Prime)
    (residue : p₀ % 28 = 5 ∨ p₀ % 28 = 13 ∨ p₀ % 28 = 17) :
    Γ ⊢[PRAAx] neg (dvd (num p₀) (num 28)) := by
  have tests := septic_square_conditions (Γ := Γ) hp residue
  exact septic_square_unit_at _ (num_prime hp) tests.andE₁ tests.andE₂

theorem septic_square_integer {p₀ : ℕ} (hp : p₀.Prime)
    (residue : p₀ % 28 = 5 ∨ p₀ % 28 = 13 ∨ p₀ % 28 = 17)
    (k F R S d a h : PTm n) (hk : Γ ⊢[PRAAx] le one k) (hd : Γ ⊢[PRAAx] le one d)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw (num p₀) k) F))
    (weight : Γ ⊢[PRAAx] septicWeightEquation (num p₀) k F R S a h) :
    let p := (num p₀ : PTm n)
    let q := pw p k
    let hq := le_trans (num_prime hp).andE₁ (le_base_pw hk)
    let c : TableContext Γ := ⟨q,F,R,S,d,hq,hF,hR⟩
    let T := sequence readT (succ d) (clearedCurve p k F R S a (coeffZero q F) d)
    constantTable c a ^ 4 = 63 →
    ∃ z : PTm n,
      let w := coeffScale q F (primePowerInverse p k (num 28)) (coeffPower q F R S z (num 3))
      Γ ⊢[PRAAx] coeffPower q F R S z (num 4) ≐ coeffScale q F (num 28) (coeffUnit q F R S) ⋏
        coeffMul q F R S w z ≐ coeffUnit q F R S ⋏
        weightedRows p k F R S (jetRescale q F R S (succ d) z T) (integerTheta 56 septicLinear d) d ⋏
        coeffMul q F R S (coeffPower q F R S z two) h ≐
          scalarImage q F R S (signedResidue p k (pairT (two*p) zero)) := by
  have tests := septic_square_conditions (Γ := Γ) hp residue
  exact septic_square_integer_at _ k F R S d a h (num_prime hp) tests.andE₁ tests.andE₂ hk hd hF hR weight

#print axioms septic_square_unit_at
#print axioms septic_square_integer_at
#print axioms septic_square_unit
#print axioms septic_square_integer

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
