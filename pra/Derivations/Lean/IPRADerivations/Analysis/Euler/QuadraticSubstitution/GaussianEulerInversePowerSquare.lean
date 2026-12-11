import IPRADerivations.Analysis.Euler.QuadraticSubstitution.GaussianEulerSquarePower
import IPRADerivations.Analysis.Euler.PositiveAxis.PositiveScaling.GaussianEulerPositiveScalingConstant
import IPRADerivations.Core.CongruenceTactic

/-! The genuine inverse power at a squared rational time, with the
coefficient doubled and the original evaluators retained. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianEulerInversePowerSquare

open_ipra
open ComplexLogarithmRemainder (add)
open GaussianEulerIntegrandName (coefficient powerExponentF powerExponentData powerRadius)
open GaussianEulerPositiveScalingConstant (nameF data exponentData radius shifted_coefficient shifted_power_data
  name_regular inverseF inverseData original_reciprocal_input original_reciprocal_is_inverse anchor)
open GaussianEulerSquarePower (doubledMinusOne doubled_coefficient original_power_at_square)
open GaussianGammaCanonicalExponent (constantF)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNameArithmetic (multiplyData subst_multiplyData)
open GaussianNameEquivalence (crossEquivalent cross_data_congr cross_symm cross_to_diagonal cross_trans cross_at)
open GaussianPositiveRationalLogarithm (logF)
open GaussianRationalHorner (ofGaussian qadd canonical_unique qadd_canonical qadd_represents ofGaussian_canonical ofGaussian_represents)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalMetric (distanceBounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "Source" => GaussianEulerPositiveScalingConstant.source

private theorem doubled_scale_coefficient (z B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] coefficient (doubledMinusOne (shifted z B) B) B ≐ ofGaussian (add z z) B := by
  let w := ofGaussian z B
  have original := ofGaussian_represents z B hB
  have multiplied := qadd_represents w w z z B hB original original
  have doubled := canonical_unique _ _ (add z z) B (qadd_canonical _ _) (ofGaussian_canonical _ _ hB) hB
    multiplied (ofGaussian_represents (add z z) B hB)
  have shifted := shifted_coefficient z B hB
  exact (doubled_coefficient _ _ hB).eqTrans ((qadd_congr shifted shifted).eqTrans doubled)

private theorem positive_at_square (z B a b : PTm n) (h : Γ ⊢[PRAAx] Source B a b) :
    Γ ⊢[PRAAx] crossEquivalent nameF nameF (data z B (a*a) (b*b)) (data (add z z) B a b) := by
  let w := doubledMinusOne (shifted z B) B
  let ℓ := GaussianPositiveRationalLogarithm.data a b
  have hc := doubled_scale_coefficient z B h.andE₁
  have ex : Γ ⊢[PRAAx] powerExponentData w B a b ≐ exponentData (add z z) B a b := by
    unfold powerExponentData exponentData
    ipra_congr (multiplyData constantF logF (var 0) (var 1) : PTm 2) with [hc, .eqRefl ℓ]
      using [subst_multiplyData]
  have r : Γ ⊢[PRAAx] powerRadius w B a b ≐ radius (add z z) B a b := by
    unfold powerRadius radius
    ipra_congr (GaussianNameBounds.U powerExponentF (var 0) : PTm 1) with [ex] using [GaussianNameBounds.subst_U]
  exact cross_data_congr _ _ _ _ _ _ (shifted_power_data z B (a*a) (b*b) h.andE₁) (congrPairT r ex)
    (original_power_at_square (shifted z B) B a b h)

theorem original_inverse_at_square (z B a b : PTm n) (h : Γ ⊢[PRAAx] Source B a b) :
    Γ ⊢[PRAAx] crossEquivalent inverseF inverseF (inverseData z B (a*a) (b*b)) (inverseData (add z z) B a b) := by
  have square : Γ ⊢[PRAAx] Source B (a*a) (b*b) :=
    .andI h.andE₁ (GaussianHarmonicLogarithmProduct.product_source a b a b (.andI h.andE₂ h.andE₂))
  have bridge := GaussianNameReciprocal.names_equivalent nameF nameF (anchor z B (a*a) (b*b))
    (anchor (add z z) B a b) (data z B (a*a) (b*b)) (data (add z z) B a b)
    (name_regular z B (a*a) (b*b) square) (name_regular (add z z) B a b h)
    (original_reciprocal_input z B (a*a) (b*b) square).andE₂
    (original_reciprocal_input (add z z) B a b h).andE₂
    (cross_to_diagonal _ _ _ _ (positive_at_square z B a b h))
  exact cross_trans _ _ _ _ _ _
    (cross_symm _ _ _ _ (original_reciprocal_is_inverse z B (a*a) (b*b) square))
    (cross_trans _ _ _ _ _ _ bridge (original_reciprocal_is_inverse (add z z) B a b h))

theorem original_observations (p q z B a b : PTm n) (h : Γ ⊢[PRAAx] Source B a b) :
    Γ ⊢[PRAAx] distanceBounded (ap2 inverseF p (inverseData z B (a*a) (b*b)))
      (ap2 inverseF q (inverseData (add z z) B a b)) (unit p+unit q) (unit p*unit q) :=
  cross_at _ _ _ _ p q (original_inverse_at_square z B a b h)

#print axioms original_inverse_at_square
#print axioms original_observations

end LeanProofs.IPRA.Analysis.GaussianEulerInversePowerSquare
