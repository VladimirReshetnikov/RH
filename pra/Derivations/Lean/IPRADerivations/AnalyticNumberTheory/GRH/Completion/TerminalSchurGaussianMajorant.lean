import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSchurGaussianComplexMass
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSchurGaussianMassReserve
import IPRADerivations.Analysis.Euler.Integration.Decay.GaussianEulerDecayOrder
import IPRADerivations.Analysis.Euler.Integration.Decay.GaussianEulerDecayFactorBounds
import IPRADerivations.Analysis.Stirling.Bounds.Multiplicative.GaussianStirlingMultiplicativeBoundsLog

/-! The rounded Gaussian dominates the original radial kernel at every
point and its actual normalized box mass is priced at the same scale. -/

set_option autoImplicit false
set_option maxHeartbeats 880000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianMajorant

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radius_power)
open GaussianEulerDecayFactorBounds (fraction_is_radius_point)
open GaussianEulerIntegrandName (decayF decayData)
open GaussianFactorBudget (power_positive)
open GaussianGammaCanonicalExponent (constantF)
open GaussianGammaWeierstrassApproximant (constant_data_cross)
open GaussianNameEquivalence (crossEquivalent cross_trans)
open GaussianNamedPositiveExponentialOrder (realOrder real_order_at)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalReciprocal (power powerF)
open GaussianStirlingMultiplicativeBoundsLog (fractions_order)
open RationalArgmin (rationalLE)
open RationalValueBounds (upper)
open TerminalSchurGaussianComplexMass (boxF data)
open TerminalSchurGaussianMassReserve (precision)
open TerminalSchurGaussianScale (scaleNumerator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- At each squared radius R/Q, the original exp(−R/(QH)) is bounded
above by the Gaussian with the chosen squared rational coefficient. -/
theorem at_radius (H D t R Q : PTm n) (hH : Γ ⊢[PRAAx] le one H) (hQ : Γ ⊢[PRAAx] le one Q) :
    let j := precision H D t
    let U := unit j
    let A := scaleNumerator H j
    Γ ⊢[PRAAx] realOrder decayF decayF
      (decayData R (H*Q)) (decayData ((U*U)*R) ((A*A)*Q)) := by
  intro j U A
  have scale := TerminalSchurGaussianScale.bounds H j hH
  have ha : Γ ⊢[PRAAx] le one A := scale.andE₁
  have h₁ := Common.one_le_mul H Q hH hQ
  have h₂ := Common.one_le_mul _ Q (Common.one_le_mul A A ha ha) hQ
  have cross : Γ ⊢[PRAAx] le (((U*U)*R)*(H*Q)) (R*((A*A)*Q)) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right (R*Q) scale.andE₂.andE₁)
  exact GaussianEulerDecayOrder.original_decay_order _ _ _ _ h₂ h₁ cross

/-- The two actual decay observations can have independent clocks. -/
theorem at_clock (H D t R Q p q : PTm n) (hH : Γ ⊢[PRAAx] le one H) (hQ : Γ ⊢[PRAAx] le one Q) :
    let j := precision H D t
    let U := unit j
    let A := scaleNumerator H j
    Γ ⊢[PRAAx] upper (fstT (ap2 decayF p (decayData R (H*Q))))
      (fstT (ap2 decayF q (decayData ((U*U)*R) ((A*A)*Q)))) (unit p+unit q) (unit p*unit q) :=
  real_order_at _ _ _ _ p q (at_radius H D t R Q hH hQ)

private theorem fraction_power (a b D : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] power (fraction a b) D ≐ fraction (pw a D) (pw b D) :=
  (congrAp2 powerF (.eqRefl D) (fraction_is_radius_point a b hb)).eqTrans
    ((radius_power a b D hb).eqTrans (fraction_is_radius_point _ _ (power_positive b D hb)).eqSymm)

/-- On normalized complex volume the upper Gaussian has exact mass N/B,
with the explicit cofinal enclosure H^D ≤ N/B ≤ H^D+2^(-t). -/
theorem mass (H D t x : PTm n) (hH : Γ ⊢[PRAAx] le one H) :
    let j := precision H D t
    let U := unit j
    let A := scaleNumerator H j
    let B := pw (U*U) D
    let N := pw (A*A) D
    let r := fraction N B
    Γ ⊢[PRAAx] crossEquivalent boxF constantF (data U A D x) r ⋏
      rationalLE (fstT (fraction (pw H D) one)) (fstT r) ⋏
      rationalLE (fstT r) (fstT (fraction (pw H D*unit t+one) (unit t))) := by
  intro j U A B N r
  have bound := TerminalSchurGaussianMassReserve.bounds H D t hH
  have hU : Γ ⊢[PRAAx] le one U := bound.andE₁
  have hA : Γ ⊢[PRAAx] le one A := bound.andE₂.andE₁
  have hB : Γ ⊢[PRAAx] le one B := bound.andE₂.andE₂.andE₁
  have mass := TerminalSchurGaussianComplexMass.cross U A D x hU hA
  have exact_mass := fraction_power (A*A) (U*U) D (Common.one_le_mul U U hU hU)
  have lower := fractions_order (pw H D) one N B (le_refl one) hB
    (le_congr (by ipra_ring) (by ipra_ring) bound.andE₂.andE₂.andE₂.andE₂.andE₁)
  have upper := fractions_order N B (pw H D*unit t+one) (unit t) hB (unit_positive t)
    (le_congr (by ipra_ring) (by ipra_ring) bound.andE₂.andE₂.andE₂.andE₂.andE₂)
  exact .andI (cross_trans _ _ _ _ _ _ mass (constant_data_cross _ _ exact_mass)) (.andI lower upper)

#print axioms at_radius
#print axioms mass

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianMajorant
