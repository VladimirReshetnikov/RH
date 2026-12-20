import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianNaturalFraction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaLeftMellinPowerNorm
import IPRADerivations.Analysis.Euler.PositiveAxis.LowerBounds.Powers.GaussianEulerLowerPowerComparison

/-! On the compact interval below one, the original strip time power has
squared norm bounded by the detector's reciprocal-time weight. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripMollifierLowPower

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (oneCode)
open GaussianCoefficientNameBounds (unit)
open GaussianEulerIntegrandName (powerF powerData power_regular)
open GaussianEulerLowerPowerCoefficients (amplification lowerMultiplier lower_multiplier_bound)
open GaussianEulerLowerPowerOrder (inputF expF radius rightData rightExpData product_input)
open GaussianEulerUpperPowerCompatibility (squareF squareData original_power_square_of_input actual_squared_norm_sample)
open GaussianGammaCanonicalExponent (constantF constant_at)
open GaussianNameEquivalence (crossEquivalent cross_symm cross_trans cross_refl)
open GaussianNamedPositiveExponentialOrder (realOrder real_order_at)
open GaussianNamedRealOrderTransport (transport upperSlack precision remove_upper_slack)
open GaussianRationalMetric (qnormSq)
open GaussianEuclideanDistanceName (fraction)
open RationalValueBounds (upper upper_congr)
open TwistThetaLeftMellinPowerNorm (halfReal original_square_cross)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem half_reference (R a b : PTm n)
    (h : Γ ⊢[PRAAx] GaussianPositiveRationalLogarithm.source a b ⋏ le a b) :
    Γ ⊢[PRAAx] crossEquivalent expF constantF (rightExpData R two a b)
      (GaussianPositiveRationalLogarithm.fraction b a) := by
  have ht : Γ ⊢[PRAAx] le one (two : PTm n) := Common.one_le_two
  have hs : Γ ⊢[PRAAx] GaussianEulerIntegrandName.source oneCode two a b := .andI ht h.andE₁
  have half : Γ ⊢[PRAAx] halfReal oneCode (two : PTm n) := by
    apply ZT.derive
    simp only [GaussianRootAlgebra.re_one, ZT.toZ_mul, ZT.toZ_ofNat, mul_one]
  have mult := lower_multiplier_bound R two ht
  have inp := product_input (amplification R) (lowerMultiplier two) a b h mult
  have original : Γ ⊢[PRAAx] crossEquivalent squareF expF (squareData oneCode two a b) (rightExpData R two a b) :=
    original_power_square_of_input oneCode two a b (amplification R) (radius R b) hs mult inp
  exact cross_trans expF squareF constantF (rightExpData R two a b) (squareData oneCode two a b)
    (GaussianPositiveRationalLogarithm.fraction b a) (cross_symm _ _ _ _ original)
    (original_square_cross oneCode two a b hs half)

/-- Compare the original squared-power name to exact reciprocal time on the
low part of the strip, using the same reference as the original left edge. -/
theorem squared_name_upper (z R B a b : PTm n)
    (h : Γ ⊢[PRAAx] GaussianEulerLowerPowerOrder.source z R B two a b) :
    Γ ⊢[PRAAx] realOrder squareF constantF (squareData z B a b)
      (GaussianPositiveRationalLogarithm.fraction b a) := by
  have hs := GaussianEulerLowerPowerComparison.old_source z R B two a b h
  have square := GaussianExponentialRealPart.square_regular powerF (powerData z B a b) (power_regular z B a b hs)
  exact transport squareF squareF expF constantF (squareData z B a b) (squareData z B a b)
    (rightExpData R two a b) (GaussianPositiveRationalLogarithm.fraction b a)
    (cross_refl _ _ square) (half_reference R a b h.andE₂)
    (GaussianEulerLowerPowerComparison.original_square_order z R B two a b h)

private theorem constant_scalar (q b a : PTm n) (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] fstT (ap2 constantF q (GaussianPositiveRationalLogarithm.fraction b a)) ≐ fraction b a :=
  (congrFst ((constant_at q (GaussianPositiveRationalLogarithm.fraction b a)).eqTrans
    (GaussianNaturalFraction.fraction_embedding b a ha).eqSymm)).eqTrans
      ((fst_pair _ _).eqTrans (RationalNormalForm.normalize_fixed_point _
        (RationalNormalForm.normalize_well_formed _ _ ha)))

private theorem squared_sample_budget (p q z R B a b : PTm n)
    (h : Γ ⊢[PRAAx] GaussianEulerLowerPowerOrder.source z R B two a b) :
    Γ ⊢[PRAAx] upperSlack (fstT (ap2 squareF p (squareData z B a b))) (fraction b a) one (unit p) one q := by
  have bound := real_order_at squareF constantF (squareData z B a b)
    (GaussianPositiveRationalLogarithm.fraction b a) p q (squared_name_upper z R B a b h)
  exact upper_congr (.eqRefl _) (constant_scalar q b a h.andE₂.andE₁.andE₁) (by ipra_ring) (.eqRefl _) bound

/-- The original power at its actual square clock costs one dyadic unit over
reciprocal time, throughout `Re(s) ≥ 1/2` and `0 < t ≤ 1`. -/
theorem original_squared_upper (p z R B a b : PTm n)
    (h : Γ ⊢[PRAAx] GaussianEulerLowerPowerOrder.source z R B two a b) :
    let x := powerData z B a b
    let k := GaussianExponentialRealPart.squarePrecision powerF p x
    Γ ⊢[PRAAx] upper (qnormSq (ap2 powerF k x)) (fraction b a) one (unit p) := by
  intro x k
  let u := fstT (ap2 squareF p (squareData z B a b))
  let q := precision u (fraction b a) (unit p) one
  exact upper_congr (actual_squared_norm_sample p z B a b) (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (remove_upper_slack u (fraction b a) one (unit p) one (squared_sample_budget p q z R B a b h))

#print axioms original_squared_upper

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripMollifierLowPower
