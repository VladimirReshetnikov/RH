import IPRADerivations.Algebra.DividedPowers.MonicFourthRoot
import IPRADerivations.Algebra.DividedPowers.SepticTangent
import IPRADerivations.Foundations.NumeralPrimes

/-! # The septic tangent after adjoining a fourth root of 63

When 3 is invertible, the single radical v determines the other
coefficient as v²/3. This works over rings with zero divisors. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

open Polynomial

namespace RationalMap

theorem septic_of_fourth_root {R : Type*} [CommRing R] (v j : R)
    (hv : v^4 = 63) (hj : 3*j = 1) :
    let z := j*v^2
    z^2 = 7 ∧ v^2 = 3*z ∧ IsUnit (v^4-64) ∧
      TangentCoordinate v (-7) (septicA (C z) Polynomial.X) (septicP (C z) Polynomial.X) 3 := by
  intro z
  have hz : z^2 = 7 := by
    calc
      z^2 = j^2 * v^4 := by unfold z; ring
      _ = 7 := by rw [hv]; linear_combination 7*(3*j+1)*hj
  have ha : v^2 = 3*z := by unfold z; rw [← _root_.mul_assoc, hj, _root_.one_mul]
  refine ⟨hz, ha, ?_, septic_tangent _ _ hz ha⟩
  rw [hv, show (63 : R) - 64 = -1 by ring]
  exact isUnit_one.neg

#print axioms septic_of_fourth_root

end RationalMap

namespace TableRing

open_ipra
open RationalMap
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteAlgebra (doubled_degree)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
  (primePowerInverse prime_power_inverse prime_not_dvd_mul)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_mul)
open LeanProofs.IPRA.PTm (num)
open Coefficients MonicCoefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem septic_table_tangent (c : TableContext Γ) (a b : PTm n)
    (root : Γ ⊢[PRAAx] coeffPower c.q c.F c.R c.S a (two*two) ≐
      coeffScalar c.q c.F c.R c.S (num 63))
    (inv : Γ ⊢[PRAAx] rem (b*num 3) c.q ≐ one) :
    let v := constantTable c a
    let z := constantTable c (coeffScale c.q c.F b (coeffPower c.q c.F c.R c.S a two))
    v^4 = 63 ∧ z^2 = 7 ∧ v^2 = 3*z ∧ IsUnit (v^4-64) ∧
      TangentCoordinate v (-7) (septicA (C z) Polynomial.X) (septicP (C z) Polynomial.X) 3 := by
  have hv : constantTable c a ^ 4 = 63 := by
    rw [← constant_table_power_four, constant_table_congr c root]
    exact (table_scalar_num c 63).trans (by norm_num)
  have hj := table_scalar_inverse c _ _ inv
  rw [table_scalar_num] at hj
  norm_num at hj
  refine ⟨hv, ?_⟩
  rw [constant_table_scale, constant_table_power_two]
  exact septic_of_fourth_root _ _ hv hj

theorem septic_extension_tangent [MonicCoefficients] [CoordinateCoefficients]
    (p k D s t u N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le one k) (hD : Γ ⊢[PRAAx] le two D)
    (odd : Γ ⊢[PRAAx] rem p two ≐ one)
    (three : Γ ⊢[PRAAx] neg (dvd p (num 3))) (seven : Γ ⊢[PRAAx] neg (dvd p (num 7))) :
    let q := pw p k
    let δ := pred q * num 63
    let F := two*(two*D)
    let T := fourthRelation q p D s u δ
    let a := monicFourthRoot p k D s t u δ
    let hq := le_trans hp.andE₁ (le_base_pw hk)
    let hJ := le_trans Common.one_le_two (doubled_degree D (le_trans Common.one_le_two hD))
    let hF := le_trans Common.one_le_two (doubled_degree (two*D) hJ)
    let ht := fourth_relation_lt q p D s u δ (le_trans Common.one_le_two hq)
    let c : TableContext Γ := ⟨q,F,T,t,N,hq,hF,ht⟩
    let v := constantTable c a
    let z := constantTable c (coeffScale q F (primePowerInverse p k (num 3)) (coeffPower q F T t a two))
    v^4 = 63 ∧ z^2 = 7 ∧ v^2 = 3*z ∧ IsUnit (v^4-64) ∧
      TangentCoordinate v (-7) (septicA (C z) Polynomial.X) (septicP (C z) Polynomial.X) 3 := by
  intro q δ F T a hq hJ hF ht c
  have unit : Γ ⊢[PRAAx] neg (dvd p (num 63)) := by
    have nd := prime_not_dvd_mul hp (prime_not_dvd_mul hp three three) seven
    ipra_rw [num_mul 3 3, num_mul 9 7] at nd using [dvd]
    exact nd
  exact septic_table_tangent c a _ (monic_fourth_root_of_unit p k D s t u _ hp hk hD odd unit)
    (prime_power_inverse _ _ _ hp hk three)

#print axioms septic_table_tangent
#print axioms septic_extension_tangent

end TableRing
end LeanProofs.IPRA.Algebra.DividedPowers
