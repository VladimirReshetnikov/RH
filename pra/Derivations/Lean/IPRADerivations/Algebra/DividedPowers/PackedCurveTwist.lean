import IPRADerivations.Algebra.DividedPowers.SeriesTwistMap
import IPRADerivations.Algebra.FiniteSeries.EvaluationKernel
import IPRADerivations.Algebra.FiniteSeries.TwistSeeds

/-! # Mapping a twist of a curve with polynomial parameters

Both constants of the curve are obtained by evaluation at the
parameter X. A homomorphism sending X to Y therefore gives the
twist at Y for the same two lists of scalar coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 9500

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open Coefficients

variable [Coefficients] [ModularCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

theorem packed_curve_twist_map [UnitalCoefficients] (φ : PTm 2)
    (p k J r t F R S x X Y D d Z g a h : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le d k)
    (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw (pw p k) J))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hom : Γ ⊢[PRAAx] coeffHom φ (pw p k) J r t (pw p k) F R S x)
    (image : Γ ⊢[PRAAx] inst2 φ X x ≐ Y)
    (twist :
      let b := packedEvalData (pw p k) J r t X D
      Γ ⊢[PRAAx] integralTwist p k J r t d two (coeffLift p k J r t Z) g
        (curveSeries p k J r t X d (inst2 packedEvalBody a b) (inst2 packedEvalBody h b))) :
    let y := packedEvalData (pw p k) F R S Y D
    Γ ⊢[PRAAx] integralTwist p k F R S d two (coeffLift p k F R S (inst2 φ Z x)) g
      (curveSeries p k F R S Y d (inst2 packedEvalBody a y) (inst2 packedEvalBody h y)) := by
  intro y
  let q := pw p k
  let b := packedEvalData q J r t X D
  have pos := le_trans Common.one_le_two hq
  have value (A : PTm n) :
      Γ ⊢[PRAAx] inst2 φ (inst2 packedEvalBody A b) x ≐ inst2 packedEvalBody A y := by
    refine (congrInst2 φ (monic_eval_at q J r t X D A) (.eqRefl x)).eqTrans ?_
    refine (coeff_map_packed_eval φ q J r t q F R S x X D A pos pos hom).eqTrans ?_
    exact (packed_eval_point_congr q F R S D A image).eqTrans (monic_eval_at _ _ _ _ _ _ _).eqSymm
  have moved := curve_twist_map φ p k J r t F R S x X Y d two (coeffLift p k J r t Z) g
    (inst2 packedEvalBody a b) (inst2 packedEvalBody h b) hp hk hq hJ hr hF hR hom image twist
  refine integral_twist_congr p k F R S d two g ?_ ?_ moved
  · exact coeff_map_power φ q J r t q F R S x Z (pw q k) hom
  · ipra_rw [value a,value h] using [subst_curveSeries]

#print axioms packed_curve_twist_map

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
