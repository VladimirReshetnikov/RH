import IPRADerivations.Algebra.DividedPowers.TableDerivativeFactor
import IPRADerivations.Algebra.DividedPowers.CurvePrimeTheta
import IPRADerivations.Algebra.DividedPowers.SepticThetaTest

/-! # The degree-seven factor in the ramified prime-row equation

The derivative of P = 1 + 2kx + 7x² + kx³ has a common factor ρ
once both k and 7 do. The full CM specialization separately assumes
that the coefficient algebra realizes the speed α = ik and k = −ρA.
This makes the Gaussian correction e = 4k equal to −4ρA. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.PTm (num)
open Coefficients RationalMap

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
variable (c : TableContext Γ)

theorem septic_derivative_factor (x P ρ : PTm n) (k : Carrier c)
    (hP : ∀ j, j ≤ 3 → rowValue c P j = septicRowP k j)
    (hk : ∃ M, k = constantTable c ρ * M)
    (h7 : ∃ M, (7 : Carrier c) = constantTable c ρ * M) :
    ∃ U, ofTable c (evalTable c.q c.F c.R c.S (succ one) (succ c.N) x
      (polyDerivative c.q c.F (succ (succ one)) P)) = constantTable c ρ * U := by
  have der := (of_table_septicP c x P k hP).2.1
  obtain ⟨a,ha⟩ := hk
  obtain ⟨b,hb⟩ := h7
  refine ⟨2 * a + 2 * b * ofTable c x + 3 * a * ofTable c x ^ 2, der.trans ?_⟩
  unfold septicPx
  rw [ha]
  linear_combination 2 * ofTable c x * hb

theorem curve_prime_theta_septic (a ρ α A B C P e H : PTm n) (i k : Carrier c)
    (hp : Γ ⊢[PRAAx] prime (num 7)) (live : Γ ⊢[PRAAx] lt (num 7) c.N)
    (hi : i ^ 2 = -1) (hk : k ^ 2 = 7)
    (ha : constantTable c a ^ 2 = 3 * k) (hα : constantTable c α = i * k)
    (factor : k = -(constantTable c ρ * constantTable c H))
    (corr : constantTable c e = 4 * k)
    (iA : Γ ⊢[PRAAx] entry A zero ≐ coeffZero c.q c.F)
    (iB : Γ ⊢[PRAAx] entry B zero ≐ coeffUnit c.q c.F c.R c.S)
    (iP : Γ ⊢[PRAAx] entry P zero ≐ coeffUnit c.q c.F c.R c.S)
    (hA : ∀ j, j ≤ 12 → rowValue c A j = septicRowA k j)
    (hB : ∀ j, j ≤ 12 → rowValue c B j = septicRowB k j)
    (hC : ∀ j, j ≤ 12 → rowValue c C j = septicRowC i k j)
    (hP : ∀ j, j ≤ 3 → rowValue c P j = septicRowP k j)
    (cal : let J := curveHistory c.q c.F c.R c.S a (coeffZero c.q c.F) c.N
      ∃ Z : Carrier c, constantTable c ρ * constantTable c (inst2 readY (num 7) J) =
        -tableScalar c (num 7) + tableScalar c (num 7) * constantTable c ρ * Z) :
    let J := curveHistory c.q c.F c.R c.S a (coeffZero c.q c.F) c.N
    ∃ Z : Carrier c, tableScalar c (num 7) * constantTable c (inst2 readX (pred (num 7)) J) =
      tableScalar c (num 7) * (4 * constantTable c H) +
        tableScalar c (num 7) * constantTable c ρ * Z := by
  refine curve_prime_theta c a (num 7) ρ α one P e H hp live iP ?_ ?_ ?_ ?_ ?_ cal
  · rw [hα,_root_.mul_pow,hi,hk,table_scalar_num]
    norm_num
  · exact ⟨-(i * constantTable c H), by rw [hα,factor]; ring⟩
  · rw [corr,factor]
    ring
  · refine septic_theta_test c a _ α A B C P i k _ hi hk ha hα ?_ iA iB hA hB hC hP
    change 14 * constantTable c (coeffZero c.q c.F) + constantTable c e = 4 * k
    rw [constant_table_zero,corr]
    ring
  · refine septic_derivative_factor c _ P ρ k hP ?_ ?_
    · exact ⟨-constantTable c H, by rw [factor]; ring⟩
    · exact ⟨constantTable c ρ * constantTable c H ^ 2, by rw [← hk,factor]; ring⟩

#print axioms septic_derivative_factor
#print axioms curve_prime_theta_septic

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
