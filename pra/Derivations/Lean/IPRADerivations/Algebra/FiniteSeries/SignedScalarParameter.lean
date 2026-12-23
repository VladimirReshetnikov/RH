import IPRADerivations.Algebra.FiniteSeries.OppositeSquare
import IPRADerivations.Algebra.FiniteSeries.SignedPower
import IPRADerivations.Algebra.FiniteSeries.SignedScalarUnits

/-! # The signed parameter relation at an arbitrary root

If X^I = −p j, take P = p. If X^(2I) = −p j² and j b = 1,
take P = −b X^I. Both choices give P j + X^I = 0, and the
second also gives P² = −p. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (pred_square_rem)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

theorem negative_parameter_sign (q F R S p X I j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (root : Γ ⊢[PRAAx] coeffPower q F R S X I ≐
      coeffScale q F p (coeffScalar q F zero zero (pred q * j))) :
    let L := coeffScalar q F R S
    Γ ⊢[PRAAx] coeffPower q F R S X I ≐ coeffScale q F p (L (pred q * j)) ⋏
      coeffAdd q F (coeffMul q F R S (L p) (L j)) (coeffPower q F R S X I) ≐ coeffZero q F := by
  intro L
  have e := MonicCoefficients.monic_same_unit q F R S hq hF hR
  have rel := root.eqTrans (scalar_right_congr q F p (scalar_right_congr q F (pred q * j) e))
  exact .andI rel ((sum_congr q F (.eqRefl _) rel).eqTrans (scalar_unit_opposite q F R S p j hq hF hR))

theorem negative_square_parameter_sign (q F R S p X I j b : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (inv : Γ ⊢[PRAAx] rem (j*b) q ≐ one)
    (root : Γ ⊢[PRAAx] coeffPower q F R S X (I+I) ≐
      coeffScale q F p (coeffScalar q F zero zero (pred q * (j*j)))) :
    let L := coeffScalar q F R S
    let P := coeffMul q F R S (coeffPower q F R S X I) (coeffScale q F (pred q) (L b))
    Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) P ≐ P ⋏
      coeffAdd q F (coeffMul q F R S P (L j)) (coeffPower q F R S X I) ≐ coeffZero q F ⋏
      coeffMul q F R S P P ≐ coeffScale q F (pred q) (L p) := by
  intro L P
  have signed := coeff_signed_power q F R S (L j) (L b) X I hq hF hR
    (scalar_unit_inverse q F R S j b hq hF hR inv)
  let U := coeffScalar q F zero zero (pred q * (j*j))
  let V := coeffScalar q F zero zero (pred q * (b*b))
  have pair := monic_scalar_pair q F R S _ _ hq hF hR
    (inverse_pair_product hq (pred_square_rem q hq) (inverse_pair_product hq inv inv))
  refine .andI signed.andE₁ (.andI signed.andE₂
    (opposite_square q F R S p X I U V (L b) hq hF hR pair root ?_))
  have e := MonicCoefficients.monic_same_unit q F R S hq hF hR
  refine (scalar_right_congr q F (pred q * (b*b)) e).eqTrans ?_
  refine (scale_mul q F (pred q) (b*b) _ (le_trans Common.one_le_two hq)).eqSymm.eqTrans ?_
  exact scalar_right_congr q F (pred q) (scalar_unit_product q F R S b b hq hF hR).eqSymm

#print axioms negative_parameter_sign
#print axioms negative_square_parameter_sign

end LeanProofs.IPRA.Algebra.FiniteSeries
