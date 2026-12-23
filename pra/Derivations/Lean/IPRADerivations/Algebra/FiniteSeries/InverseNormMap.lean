import IPRADerivations.Algebra.FiniteSeries.IntegralTwistMap
import IPRADerivations.Algebra.FiniteSeries.TwistSeeds

/-! # Transport of the inverse norm equation

A homomorphism of coefficient rings of the same precision carries
the point and the error to witnesses at the same scalar weight. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] [ModularCoefficients] [UnitalCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

theorem inverse_norm_residue_map (φ : PTm 2) (p k J r t F R S x Z g V : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw (pw p k) J))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hom : Γ ⊢[PRAAx] coeffHom φ (pw p k) J r t (pw p k) F R S x)
    (inv : Γ ⊢[PRAAx] inverseNormResidue p k J r t Z g V) :
    Γ ⊢[PRAAx] inverseNormResidue p k F R S (inst2 φ Z x) g (inst2 φ V x) := by
  let q := pw p k
  unfold inverseNormResidue at inv ⊢
  have mul := coeff_map_mul φ q J r t q F R S x (coeffPower q J r t Z (succ p))
    (coeffScalar q J r t g) hom
  have lhs := mul.eqTrans (mul_pair_congr q F R S
    (coeff_map_power φ q J r t q F R S x Z (succ p) hom)
    (coeff_map_scalar φ q J r t q F R S x g hq hJ hr hq hF hR hom))
  refine lhs.eqSymm.eqTrans ((congrInst2 φ inv (.eqRefl x)).eqTrans ?_)
  exact (coeff_map_add φ q J r t q F R S x _ _ hom).eqTrans
    (sum_congr q F hom.andE₂.andE₁
      (coeff_map_scale_of_hom φ q J r t q F R S x p V hq hJ hr hq hF hR hom))

#print axioms inverse_norm_residue_map

end LeanProofs.IPRA.Algebra.FiniteSeries
