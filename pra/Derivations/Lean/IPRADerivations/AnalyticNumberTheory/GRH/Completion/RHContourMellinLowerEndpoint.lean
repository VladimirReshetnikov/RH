import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinTaylor

/-! Power observations at the lower endpoint of the Mellin grid,
where its two literal time coordinates agree. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinLowerEndpoint

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerIntegrandName (coefficient)
open GaussianEulerPowerIncrement (point)
open GaussianGammaCanonicalTailExponential (scalar_zero_point)
open GaussianPositiveRationalLogarithm (sample)
open GaussianPositiveRationalLogarithmProperness (original_finite_difference sample_interval_error)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalFiniteSum (sum_index_congr)
open GaussianRationalHorner (qmul qzero)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPolynomialExponential (scalarBody scalarSum)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalSyntheticDivision (qone)
open RHContourMellinTaylor (logCost order power_distance)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem log_at_equal (p b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] distanceBounded (sample p b b) qzero (num 8) (unit p) := by
  have read := (original_finite_difference b b (GammaEulerConstantName.mesh p) hb hb).eqSymm.eqTrans
    (GaussianCoefficientNormOrder.qsub_self _)
  exact distance_congr (.eqRefl _) read (.eqRefl _) (.eqRefl _)
    (sample_interval_error p b b (.andI hb hb))

theorem power_at_equal (p z B b M m : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hb : Γ ⊢[PRAAx] le one b)
    (coef : Γ ⊢[PRAAx] bounded (coefficient z B) M one)
    (clock : Γ ⊢[PRAAx] le m p) : Γ ⊢[PRAAx] distanceBounded (point p z B b b) qone (num 5) (unit m) := by
  let t := GaussianRootSchedule.binaryLength (logCost M zero m)
  let d := order M zero m
  have q0 : Γ ⊢[PRAAx] bounded qzero zero one :=
    (GaussianReconstructionRoots.distance_zero_iff qzero zero one (le_refl _)).iffMp
      (distance_refl_zero qzero one (le_refl _))
  have read : Γ ⊢[PRAAx] scalarSum (qmul (coefficient z B) qzero) d ≐ qone :=
    (sum_index_congr scalarBody (.eqRefl _) (GaussianRationalSyntheticDivision.qmul_zero_right _)).eqTrans
      (scalar_zero_point _)
  exact distance_congr (.eqRefl _) read (.eqRefl _) (.eqRefl _)
    (distance_symmetric _ _ _ _ (unit_positive m)
      (power_distance z B b b M zero qzero d t p m (.andI hB (.andI hb hb)) coef q0
        (distance_symmetric _ _ _ _ (unit_positive t) (log_at_equal t b hb))
        (GaussianRootSchedule.binary_length_correct _).andE₁ (le_refl _) clock))

#print axioms log_at_equal
#print axioms power_at_equal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinLowerEndpoint
