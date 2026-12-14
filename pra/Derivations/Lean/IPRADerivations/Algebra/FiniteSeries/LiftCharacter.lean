import IPRADerivations.Algebra.FiniteSeries.TwistPrecision
import IPRADerivations.Algebra.FiniteSeries.ScalarCharacter
import IPRADerivations.Algebra.FiniteSeries.CoefficientLift
import IPRADerivations.Algebra.FiniteSeries.InverseCharacter

/-! # Lift an inverse norm equation from the residue algebra

It suffices that g times Z^(p+1) equals one up to a multiple of p.
The two different lifts then give an exact inverse pair at precision
p^k. In particular the coefficient lift has period dividing p²−1. -/

set_option autoImplicit false
set_option maxHeartbeats 1630000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

variable [ModularCoefficients]

theorem coeff_lift_character (p k F R S Z g V d : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hg : Γ ⊢[PRAAx] neg (dvd p g))
    (seed : Γ ⊢[PRAAx] coeffMul (pw p k) F R S (coeffPower (pw p k) F R S Z (succ p))
      (coeffScalar (pw p k) F R S g) ≐
      coeffAdd (pw p k) F (coeffUnit (pw p k) F R S) (coeffScale (pw p k) F p V)) :
    let q := pw p k
    Γ ⊢[PRAAx] coeffMul q F R S (coeffPower q F R S (coeffLift p k F R S Z) (succ p))
      (coeffScalar q F R S (twistExponent p k d g)) ≐ coeffUnit q F R S := by
  let q := pw p k
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have lift := coeff_principal_period _ _ _ _ _ _ _ hp.andE₁ hk hF hR seed
  refine Prf.eqTrans ?_ lift
  refine Prf.eqTrans ?_ (coeff_power_product _ _ _ _ _ _ _ hq hF hR).eqSymm
  refine mul_pair_congr _ _ _ _ ?_ ?_
  · refine (coeff_power_mul _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans ?_
    exact (coeff_power_congr _ _ _ _ (.eqRefl _) (mul_comm _ _)).eqTrans
      (coeff_power_mul _ _ _ _ _ _ _ hq hF hR)
  · exact (coeff_scalar_congr q F R S _ _ (le_trans Common.one_le_two hq)
      (twist_exponent_power p k d g hp hk hg).eqSymm).eqTrans
        (coeff_scalar_power _ _ _ _ _ _ hq hF hR).eqSymm

theorem coeff_lift_square_period (p k F R S Z g V : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hg : Γ ⊢[PRAAx] neg (dvd p g))
    (seed : Γ ⊢[PRAAx] coeffMul (pw p k) F R S (coeffPower (pw p k) F R S Z (succ p))
      (coeffScalar (pw p k) F R S g) ≐
      coeffAdd (pw p k) F (coeffUnit (pw p k) F R S) (coeffScale (pw p k) F p V)) :
    Γ ⊢[PRAAx] coeffPower (pw p k) F R S (coeffLift p k F R S Z) (pred (pw p two)) ≐
      coeffUnit (pw p k) F R S := by
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  refine coeff_square_period _ _ _ _ _ _ _ hp.andE₁ hq hF hR ?_
    (coeff_lift_character p k F R S Z g V zero hp hk hF hR hg seed)
  exact (coeff_scalar_power _ _ _ _ _ _ hq hF hR).eqTrans
    (coeff_scalar_of_one _ _ _ _ _ hq hF hR (twist_exponent_unit _ _ _ _ hp hk hg))

#print axioms coeff_lift_character
#print axioms coeff_lift_square_period

end LeanProofs.IPRA.Algebra.FiniteSeries
