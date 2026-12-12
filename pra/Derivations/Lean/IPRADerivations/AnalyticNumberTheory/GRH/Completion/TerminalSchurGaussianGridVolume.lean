import IPRADerivations.Analysis.Integration.RiemannSums.GaussianRationalRiemannRefinement
import IPRADerivations.Analysis.Polynomials.Coefficients.Operations.GaussianPolynomialCoefficientDifferences
import IPRADerivations.Analysis.FiniteOperations.FiniteProducts.GaussianProductStability
import IPRADerivations.Foundations.PowerTactics

/-! The signed box has (2M)^D words. Each has weight (C/(EM))^D.
Multiplying a uniform observation error by the total box volume
cancels the full mesh count, including arbitrary dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianGridVolume

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianFactorBudget (power_positive)
open GaussianPolynomialCoefficientDifferences (scalar_scaled_difference)
open GaussianProductStability (power_product)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (power bounded_power bounded_product bound_congr)
open GaussianRationalRiemannRefinement (weight weight_bound termsDistance)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Exact error allowance after summation on the actual signed box.
The bound depends on the axis span C/E and no longer grows with M. -/
theorem weighted_sum_error (f g : PTm 2) (D M C E x y A B : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hE : Γ ⊢[PRAAx] le one E) (hB : Γ ⊢[PRAAx] le one B)
    (rows : Γ ⊢[PRAAx] termsDistance f g (pw (two*M) D) x y A B) :
    let N := pw (two*M) D
    let W := power (weight C E M) D
    Γ ⊢[PRAAx] distanceBounded (qmul W (sum f N x)) (qmul W (sum g N y))
      (A*pw (two*C) D) (B*pw E D) := by
  intro N W
  let S := sum f N x
  let T := sum g N y
  let K := pw M D
  let m := A*pw (two*C) D
  let b := B*pw E D
  have hb := Common.one_le_mul B (pw E D) hB (power_positive E D hE)
  have hk := power_positive M D hM
  have hp := Common.one_le_mul E M hE hM
  have powerBound := bounded_power (weight C E M) C (E*M) D hp (weight_bound C E M hE hM)
  have scaled : Γ ⊢[PRAAx] distanceBounded (qmul W S) (qmul W T) (pw C D*(N*A)) (pw (E*M) D*B) :=
    bound_congr (scalar_scaled_difference W S T).eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_product _ _ _ _ _ _ (power_positive _ _ hp) hB powerBound
        (GaussianRationalRiemannRefinement.sum_distance f g N x y A B hB rows))
  have num : Γ ⊢[PRAAx] pw C D*(N*A) ≐ K*m := by
    dsimp only [N,K,m]
    ipra_pow_eq with [power_product two M D,power_product two C D]
  have den : Γ ⊢[PRAAx] pw (E*M) D*B ≐ K*b := by
    dsimp only [K,b]
    ipra_pow_eq with [power_product E M D]
  have expanded := distance_congr (.eqRefl _) (.eqRefl _) num den scaled
  exact distance_radius_mono (qmul W S) (qmul W T) (K*m) (K*b) m b (Common.one_le_mul K b hk hb) hb
    (le_congr (by ipra_ring) (.eqRefl _) (le_refl _)) expanded

#print axioms weighted_sum_error

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianGridVolume
