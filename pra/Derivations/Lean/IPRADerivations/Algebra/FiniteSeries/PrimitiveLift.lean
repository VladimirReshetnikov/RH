import IPRADerivations.Algebra.FiniteSeries.CoefficientFrobenius
import IPRADerivations.Algebra.FiniteSeries.PowerSeparator
import IPRADerivations.Algebra.FiniteSeries.SeedProjection

/-! # The primitive-residue test survives coefficient lifting

An exact separator D satisfies D = 1 + AD. Raising this identity
to a power of p gives a separator with an explicit error divisible
by p. Applying this to each tested power works for any test bound,
independently of the period of the original element. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem separator_frobenius (p k F R S A D e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (sep : let q := pw p k
      Γ ⊢[PRAAx] D ≐ coeffAdd q F (coeffUnit q F R S) (coeffMul q F R S A D)) :
    let q := pw p k
    let m := pw p e
    Γ ⊢[PRAAx] separationEquation p k F R S (coeffPower q F R S A m) (coeffPower q F R S D m)
      (frobeniusError q F R S (coeffMul q F R S A D) (coeffUnit q F R S) p e) := by
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  refine (coeff_power_congr _ _ _ _ sep (.eqRefl _)).eqTrans ?_
  refine (coeff_frobenius_with_error _ _ _ _ _ _ p e hq hF hR hp).eqTrans ?_
  exact sum_congr _ _ (sum_congr _ _ (coeff_unit_power _ _ _ _ _ hq hF hR) (.eqRefl _))
    (coeff_power_product _ _ _ _ _ _ _ hq hF hR)

variable [ModularCoefficients]

theorem separation_error_frobenius (p k F R S A e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (sep : Γ ⊢[PRAAx] separationError p k F R S A) :
    Γ ⊢[PRAAx] separationError p k F R S (coeffPower (pw p k) F R S A (pw p e)) := by
  have exactSep := separated_of_error_witness _ _ _ _ _ _ hp.andE₁ hk hF hR sep
  unfold separatedFromOne at exactSep
  ipra_obtain inv := exactSep with [hp,hk,hF,hR] using [subst_prime,pw,subst_separationError,subst_coeffPower]
  exact separation_error_intro _ _ _ _ _ _ _ _
    (separator_frobenius _ _ _ _ _ _ _ _ hp hk hF hR inv)

theorem separation_error_lift_power (p k F R S Z i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (sep : Γ ⊢[PRAAx] separationError p k F R S (coeffPower (pw p k) F R S Z i)) :
    Γ ⊢[PRAAx] separationError p k F R S (coeffPower (pw p k) F R S (coeffLift p k F R S Z) i) := by
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  let q := pw p k
  have eq : Γ ⊢[PRAAx] coeffPower q F R S (coeffLift p k F R S Z) i ≐
      coeffPower q F R S (coeffPower q F R S Z i) (pw p (k*k)) := by
    refine (coeff_power_mul _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans ?_
    refine (coeff_power_congr _ _ _ _ (.eqRefl _) (mul_comm _ _)).eqTrans ?_
    exact (coeff_power_mul _ _ _ _ _ _ _ hq hF hR).eqTrans
      (coeff_power_congr _ _ _ _ (.eqRefl _) (pw_pow _ _ _))
  ipra_rw [eq] using [subst_separationError]
  exact separation_error_frobenius _ _ _ _ _ _ _ hp hk hF hR sep

theorem coeff_lift_primitive (p k F R S Z m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (test : Γ ⊢[PRAAx] primitiveResidue p k F R S Z m) :
    Γ ⊢[PRAAx] primitiveResidue p k F R S (coeffLift p k F R S Z) m := by
  unfold primitiveResidue at test ⊢
  ipra_enter [hi,ne] with [hp,hk,hF,hR] using [subst_prime,pw,subst_coeffLift]
  exact separation_error_lift_power _ _ _ _ _ _ _ hp hk hF hR ((test.allOpen.wk2.impE hi).impE ne)

#print axioms separator_frobenius
#print axioms separation_error_frobenius
#print axioms separation_error_lift_power
#print axioms coeff_lift_primitive

end LeanProofs.IPRA.Algebra.FiniteSeries
