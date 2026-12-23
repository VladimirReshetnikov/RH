import IPRADerivations.Algebra.FiniteSeries.TranslatedRootEvaluation
import IPRADerivations.Algebra.FiniteSeries.ParameterTowerHom
import IPRADerivations.Algebra.FiniteSeries.IntegralTwistMap

/-! # The translated extension over a specified parameter

Evaluation at B gives a homomorphism taking Y² + δ to X whenever
B² + δ = X and X^D = p u hold in the target. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 11500

namespace LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients

open_ipra
open Coefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra (doubled_degree)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis)

variable [Coefficients] [ModularCoefficients] [CoordinateCoefficients] [MonicCoefficients]
  [UnitalCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem translated_parameter_map (q p D t u δ F R S B X : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hB : Γ ⊢[PRAAx] coeffScale q F one B ≐ B)
    (image : Γ ⊢[PRAAx] translatedSquare q F R S B δ ≐ X)
    (pow : Γ ⊢[PRAAx] coeffPower q F R S X D ≐ coeffScale q F p (coeffScalar q F R S u)) :
    let J := two*D
    let r := translatedRelation q p D u δ
    let z := packedEvalData q F R S B J
    Γ ⊢[PRAAx] coeffHom packedEvalBody q J r t q F R S z ⋏
      inst2 packedEvalBody (translatedParameter q p D t u δ) z ≐ X := by
  intro J r z
  let Y := basis q J one
  have dim := doubled_degree D hD
  have hJ := le_trans Common.one_le_two dim
  have hr := translated_relation_lt q p D u δ (le_trans Common.one_le_two hq)
  have root := (coeff_power_congr q F R S image (.eqRefl D)).eqTrans pow
  have hom := translated_root_hom q p D t u δ F R S B hq hD hF hR root
  have gen := parameter_tower_generator q F R S B J hq hF hR dim hB
  refine .andI hom ?_
  refine (coeff_map_add packedEvalBody q J r t q F R S z
    (coeffPower q J r t Y two) (coeffScalar q J r t δ) hom).eqTrans ?_
  refine Prf.eqTrans ?_ image
  exact sum_congr q F ((coeff_map_power packedEvalBody q J r t q F R S z Y two hom).eqTrans
    (coeff_power_congr q F R S gen (.eqRefl _)))
    (coeff_map_scalar packedEvalBody q J r t q F R S z δ hq hJ hr hq hF hR hom)

#print axioms translated_parameter_map

end LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
