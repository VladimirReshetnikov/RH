import IPRADerivations.Algebra.FiniteSeries.FourierArgumentAction
import IPRADerivations.Algebra.FiniteSeries.ScalarUnits
import IPRADerivations.Algebra.FiniteSeries.RescaleProduct
import IPRADerivations.Algebra.FiniteSeries.RationalRootWords
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Euler

/-! # Combine a scalar denominator with a change of variable

The inverse scalar lives at the current precision. The power
relation uses the original natural denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem scaled_argument_unit (q F R S a c u z g b : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (norm : Γ ⊢[PRAAx] rem (a*c) q ≐ one)
    (inv : Γ ⊢[PRAAx] coeffMul q F R S u z ≐ coeffUnit q F R S)
    (power : Γ ⊢[PRAAx] coeffPower q F R S z g ≐ coeffScalar q F R S b) :
    let W := coeffMul q F R S (coeffScalar q F R S a) u
    let Z := coeffMul q F R S (coeffScalar q F R S c) z
    Γ ⊢[PRAAx] coeffMul q F R S W Z ≐ coeffUnit q F R S ⋏
      coeffPower q F R S Z g ≐ coeffScalar q F R S (pw c g * b) := by
  refine .andI ((coeff_mul_interchange _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_)
    ((coeff_power_product _ _ _ _ _ _ _ hq hF hR).eqTrans ?_)
  · exact (mul_pair_congr _ _ _ _ (scalar_unit_inverse _ _ _ _ _ _ hq hF hR norm) inv).eqTrans
      (unit_square _ _ _ _ hq hF hR)
  · exact (mul_pair_congr _ _ _ _ (coeff_scalar_power _ _ _ _ _ _ hq hF hR) power).eqTrans
      (coeff_scalar_mul _ _ _ _ _ _ hq hF hR)

/-- Read a product at inverse multiplier a using just the rational
word comparison at multiplier one. The entire jet is scaled by c. -/
theorem fourier_scaled_words (p k F R S X d L Q H Z K w a c B T : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) (fit : Γ ⊢[PRAAx] le L (Q*w))
    (norm : Γ ⊢[PRAAx] rem (a*c) (pw p k) ≐ one) :
    let q := pw p k
    let M := fun s => copyMatrix q F Q H w (fourierTable q F R S Q H Z K s)
    let P := matrixProduct q F R S d L (w*H)
    (Γ ⊢[PRAAx] scaledWords p k F R S X d L B (P (M one) T)) →
    (Γ ⊢[PRAAx] scaledWords p k F R S X d L B
      (P (M a) (jetRescale q F R S (succ d) (coeffScalar q F R S c) T))) := by
  intro q M P hb
  have res := (rem_of_eq (mul_comm c a)).eqTrans (norm.eqTrans (Euler.rem_small hq hq).eqSymm)
  have image : Γ ⊢[PRAAx] P (M a) (jetRescale q F R S (succ d) (coeffScalar q F R S c) T) ≐
      P (M one) T := fourier_product_argument q F R S d L Q H Z K w a one c T hq hF hR fit res
  ipra_rw [image] using [subst_scaledWords]
  exact hb

#print axioms scaled_argument_unit
#print axioms fourier_scaled_words

end LeanProofs.IPRA.Algebra.FiniteSeries
