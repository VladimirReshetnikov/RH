import IPRADerivations.AnalyticNumberTheory.GRH.Completion.HeadedStartLogBridge
import IPRADerivations.Analysis.Series.Harmonic.RationalHarmonicIntervalProduct
import IPRADerivations.Analysis.Polynomials.Coefficients.GaussianRationalCoefficientScaling
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower
import IPRADerivations.Analysis.Exponential.Estimates.Lipschitz.GaussianRationalUniformExponentialLipschitz
import IPRADerivations.Analysis.Exponential.FiniteSeries.Products.GaussianScalarExponentialProductTail
import IPRADerivations.Analysis.Polynomials.Translation.GaussianInverseBinomialRows

/-! Finite change of base for the log arguments of the anchored window.
The integer log of the anchor and the two rational node logs all use
their original harmonic mesh representatives. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeadedStartWindowLog

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GammaEulerConstantName (mesh mesh_positive)
open GaussianGammaFiniteApproximantName (logF log_sample_at)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_den distance_symmetric distance_triangle_same)
open GaussianRationalHorner (qadd qmul qmul_canonical positive_product)
open GaussianRationalMetric (bounded distanceBounded qnegative)
open GaussianRationalPolynomialExponential (scalarSum)
open GaussianScalarExponentialProductTail (rectangleCutoff actual_scalar_product_dyadic)
open GaussianPositiveRationalLogarithm (sample)
open GaussianPositiveRationalLogarithmProperness (sample_interval_error)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianRationalPowerDifference (distance_refl_zero)
open RationalGaussianEmbedding (embed embed_congr)
open RationalHarmonicInterval (interval)
open RationalGaussianNameEmbedding (distance_from_radius)
open HeadedStartLogBridge (harmonic_same_mesh)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- On the original samples, `log a/b` is within `20/2^p` of
`log A + log a/(bA)`. Here `A` is the literal integer anchor and the
window can use this bound at every one of its positive rational nodes. -/
theorem window_log_change_base (p A a b : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] distanceBounded (sample p a b)
      (qadd (ap2 logF p A) (sample p a (b*A))) (num 20) (unit p) := by
  let Q := mesh p
  let U := unit p
  let base := ap2 logF p A
  let ordinary := embed (interval a b Q)
  let product := embed (interval (A*a) (one*(b*A)) Q)
  let anchored := embed (interval a (b*A) Q)
  have hQ := mesh_positive (Γ := Γ) p
  have hU := unit_positive (Γ := Γ) p
  have hAB := positive_product _ _ hb hA
  have hQge : Γ ⊢[PRAAx] le U Q := by
    unfold U Q mesh
    exact le_of_eq_add (d := num 3*unit p) (by unfold GammaEulerConstantName.unit unit; ipra_ring)
  have hproduct : Γ ⊢[PRAAx] le one (A*a) := positive_product _ _ hA ha
  have hden : Γ ⊢[PRAAx] le one (one*(b*A)) := positive_product _ _ (le_refl one) hAB
  have ratios := RationalHarmonicInterval.equal_ratio_finite a b (A*a) (one*(b*A)) Q
    ha hb hproduct hden hQ (by ipra_ring)
  have hsim : Γ ⊢[PRAAx] distanceBounded ordinary product two U :=
    distance_radius_mono_den hU hQge (distance_from_radius _ _ _ _ hQ ratios)
  have anchorRead : Γ ⊢[PRAAx] base ≐ embed (interval A one Q) :=
    (log_sample_at p A).eqTrans (embed_congr (harmonic_same_mesh A Q hA))
  have hsum : Γ ⊢[PRAAx] distanceBounded product (qadd base anchored) two U :=
    distance_radius_mono_den hU hQge <|
      distance_congr (.eqRefl _) (qadd_congr anchorRead.eqSymm (.eqRefl _)) (.eqRefl _) (.eqRefl _)
        (RationalHarmonicIntervalProduct.finite_product_error A one a (b*A) Q hA (le_refl one) ha hAB hQ)
  have ordinaryError := sample_interval_error p a b (.andI ha hb)
  have anchoredError := sample_interval_error p a (b*A) (.andI ha hAB)
  have retime := GaussianNameArithmetic.sum_distance base base anchored (sample p a (b*A)) zero (num 8) U hU
    (distance_refl_zero base U hU) (distance_symmetric _ _ _ _ hU anchoredError)
  have main := distance_triangle_same _ _ _ _ _ _ hU
    (distance_triangle_same _ _ _ _ _ _ hU ordinaryError hsim) hsum
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _) <|
    distance_triangle_same _ _ _ _ _ _ hU main retime

/-- The finite exponential samples of the anchor factor and the ordinary
node power multiply to the anchored node power, including at complex
spectral points. All three series are taken at the same paid degree. -/
theorem anchor_normalizes_power (p A a b s S R : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (hR : Γ ⊢[PRAAx] le one R) (hs : Γ ⊢[PRAAx] bounded s S one)
    (hbase : Γ ⊢[PRAAx] bounded (qmul s (ap2 logF p A)) R one)
    (hnode : Γ ⊢[PRAAx] bounded (qmul (qnegative s) (sample p a b)) R one)
    (hanchored : Γ ⊢[PRAAx] bounded (qmul (qnegative s) (sample p a (b*A))) (two*R) one) :
    let K := rectangleCutoff R p
    Γ ⊢[PRAAx] distanceBounded
      (qmul (scalarSum (qmul s (ap2 logF p A)) K) (scalarSum (qmul (qnegative s) (sample p a b)) K))
      (scalarSum (qmul (qnegative s) (sample p a (b*A))) K)
      (one+pw (num 3) (two*R)*(zero+S*num 20)) (unit p) := by
  intro K
  let L := ap2 logF p A
  let M := sample p a (b*A)
  let u := qmul s L
  let v := qmul (qnegative s) (sample p a b)
  let w := qmul (qnegative s) M
  have hU := unit_positive (Γ := Γ) p
  have hsneg := GaussianRationalReciprocal.bounded_negative s S one (le_refl one) hs
  have split := GaussianRationalRoundedPower.distance_mul_left_one hU hsneg (window_log_change_base p A a b hA ha hb)
  have joined := GaussianNameArithmetic.sum_distance u u _ _ zero (S*num 20) _ hU
    (distance_refl_zero u _ hU) split
  have splitAnchor : Γ ⊢[PRAAx] qmul (qnegative s) (qadd L M) ≐ qadd (qnegative u) w :=
    (GaussianRationalCoefficientScaling.qmul_add (qnegative s) L M).eqTrans
      (qadd_congr (GaussianInverseBinomialRows.negative_product s L).eqSymm (.eqRefl _))
  have e : Γ ⊢[PRAAx] qadd u (qmul (qnegative s) (qadd L M)) ≐ w :=
    (qadd_congr (.eqRefl _) splitAnchor).eqTrans <|
      (GaussianRationalSumAlgebra.qadd_associative u (qnegative u) w).eqSymm.eqTrans
        ((qadd_congr (GaussianCoefficientNormOrder.qsub_self u) (.eqRefl _)).eqTrans
          (GaussianRationalSyntheticDivision.qzero_add w (qmul_canonical _ _)))
  have close : Γ ⊢[PRAAx] distanceBounded (qadd u v) w (zero+S*num 20) (unit p) :=
    distance_congr (.eqRefl _) e (.eqRefl _) (.eqRefl _) joined
  have hsum : Γ ⊢[PRAAx] bounded (qadd u v) (two*R) one :=
    GaussianRationalReciprocal.bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
      (GaussianRationalPowerDifference.bounded_sum_same _ _ _ _ _ (le_refl one) hbase hnode)
  exact distance_triangle_same _ _ _ _ _ _ hU (actual_scalar_product_dyadic u v R p hR hbase hnode)
    (GaussianRationalUniformExponentialLipschitz.scalar_sum_lipschitz _ _ (two*R) _ _ K hU hsum hanchored close)

#print axioms window_log_change_base
#print axioms anchor_normalizes_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeadedStartWindowLog
