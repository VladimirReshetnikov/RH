import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderMellinUpperEndpointNorm
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderMellinSignedPowerOrder
import IPRADerivations.Analysis.Euler.PositiveAxis.LowerBounds.LowTime.GaussianEulerLowTimeReciprocalReference

/-! At the computed integer cutoff E^W, the original power with
exponent -1/W has the exact named value 1/E. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderMellinDecayBenchmark

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono_den)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_bounded radius_represents)
open GaussianEulerIntegrandName (coefficient powerExponentF powerExponentData powerF powerData powerRadius power_input
  power_exponent_at power_exponent_regular)
open GaussianEulerPowerIncrement (point)
open GaussianGammaCanonicalExponent (constantF constant_at)
open GaussianHarmonicLogarithmName (cross_original)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same distance_two_errors)
open GaussianRationalHorner (qmul positive_product canonical_unique represents_congr)
open GaussianRationalMetric (distanceBounded qnegative)
open GaussianRationalNaturalScale (natScale naturalPoint)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (distance_mul_left distance_mul_left_one)
open GaussianRationalSyntheticDivision (qone qmul_congr)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open ComplexLogarithmRemainder (scale oneCode)
open GaussianRootAlgebra (sub equal equal_of_values)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def reference (W : PTm n) : PTm n := scale (pred W) oneCode
ipra_subst reference

theorem reference_coefficient (W : PTm n) (hW : Γ ⊢[PRAAx] le one W) :
    Γ ⊢[PRAAx] coefficient (reference W) W ≐ qnegative (radiusPoint one W) := by
  let u := sub (reference W) (scale W oneCode)
  let r := radiusPoint one W
  have eq : Γ ⊢[PRAAx] equal u (ComplexLogarithmRemainder.neg (radiusNumerator one)) := by
    apply equal_of_values <;> simp only [u,reference,radiusNumerator,GaussianRootAlgebra.re_sub,
      GaussianRootAlgebra.im_sub,GaussianRootAlgebra.re_scale,GaussianRootAlgebra.im_scale,
      GaussianRootAlgebra.re_neg,GaussianRootAlgebra.im_neg,GaussianRootAlgebra.re_one,GaussianRootAlgebra.im_one,
      ComplexLogarithmRemainder.eval_re_code,ComplexLogarithmRemainder.eval_im_code,ZT.toZ_ofNat] <;> ipra_simps
    · rw [natEq (Common.pos_of_one_le hW)]
      ipra_simps
      ring
    · ring
  have rep := GaussianEulerIntegrandName.coefficient_represents (reference W) W hW
  exact canonical_unique _ _ _ W (GaussianRationalMetric.qsub_canonical _ _)
    (GaussianRationalMetric.qnegative_canonical _) hW (represents_congr (.eqRefl _) eq (.eqRefl _) rep)
    (GaussianRationalMetric.qnegative_represents _ _ _ (radius_represents one W hW))

private theorem reference_rebase (p E W : PTm n) (hW : Γ ⊢[PRAAx] le one W) : Γ ⊢[PRAAx]
    qmul (coefficient (reference W) W) (natScale W (GaussianHarmonicLogarithmName.sample p E one)) ≐
      GaussianHarmonicLogarithmName.sample p one E := by
  let l := GaussianHarmonicLogarithmName.sample p E one
  let c := coefficient (reference W) W
  let r := radiusPoint one W
  have plainW : Γ ⊢[PRAAx] naturalPoint W ≐ radiusPoint W one :=
    GaussianEulerDecayFactorBounds.fraction_is_radius_point W one (le_refl _)
  have prod : Γ ⊢[PRAAx] qmul c (naturalPoint W) ≐ qnegative qone :=
    (qmul_congr (reference_coefficient W hW) plainW).eqTrans
      ((GaussianInverseBinomialRows.negative_product r (radiusPoint W one)).eqSymm.eqTrans
        (GaussianInverseBinomialRows.negative_congr (GaussianRationalTravelScaling.inverse_radius W one hW (le_refl _))))
  have last : Γ ⊢[PRAAx] qmul (qnegative qone) l ≐ qnegative l :=
    (GaussianInverseBinomialRows.negative_product qone l).eqSymm.eqTrans
      (GaussianInverseBinomialRows.negative_congr ((qmul_commutative _ _).eqTrans
        (qmul_one_right l (GaussianHarmonicLogarithmName.sample_real p E one).andE₁)))
  exact (qmul_congr (.eqRefl _) (GaussianRationalNaturalScale.natScale_as_product W l)).eqTrans
    ((qmul_associative _ _ _).eqSymm.eqTrans ((qmul_congr prod (.eqRefl _)).eqTrans
      (last.eqTrans (GaussianEulerLowerPowerRebasing.reciprocal_sample p E one))))

private theorem reference_log_diagonal (p E W : PTm n) (hE : Γ ⊢[PRAAx] le one E) (hW : Γ ⊢[PRAAx] le one W) :
    Γ ⊢[PRAAx] distanceBounded (ap2 powerExponentF p (powerExponentData (reference W) W (pw E W) one))
      (GaussianHarmonicLogarithmName.sample p one E) (num 6) (unit p) := by
  let T := pw E W
  let X := GaussianPositiveRationalLogarithm.data T one
  let Y := GaussianHarmonicLogarithmName.data T one
  let c := coefficient (reference W) W
  let u := GaussianEulerIntegrandName.powerClock p (reference W) W T one
  let U := unit p
  let V := unit u
  have hp : Γ ⊢[PRAAx] le one U := unit_positive p
  have hu : Γ ⊢[PRAAx] le one V := unit_positive u
  have later : Γ ⊢[PRAAx] le p u := GaussianEulerPowerExponentIncrement.clock_later _ _ _ _ _
  have grow : Γ ⊢[PRAAx] le U V := GaussianExponentialReference.unit_monotone later
  have hT : Γ ⊢[PRAAx] le one T := pw_one_le hE W
  have cB : Γ ⊢[PRAAx] GaussianRationalMetric.bounded c one W :=
    GaussianRationalReciprocal.bound_congr (reference_coefficient W hW).eqSymm (.eqRefl _) (.eqRefl _)
      (GaussianRationalReciprocal.bounded_negative _ _ _ hW (radius_bounded one W hW))
  have raw := GaussianEulerUpperPowerCompatibility.later_cross GaussianPositiveRationalLogarithm.logF
    GaussianHarmonicLogarithmName.nameF X Y p u u later later (cross_original T one (.andI hT (le_refl _)))
  have first := distance_congr (power_exponent_at p (reference W) W T one).eqSymm (.eqRefl _) (one_mul two) (.eqRefl _)
    (distance_mul_left_one hp (bounded_radius_mono_den (le_refl _) hW cB) raw)
  have diag := GaussianHarmonicLogarithmPower.finite_sample_error u E one W (.andI hE (le_refl one))
  have align : Γ ⊢[PRAAx] GaussianHarmonicLogarithmName.sample u T one ≐
      GaussianHarmonicLogarithmName.sample u T (pw one W) := by
    ipra_congr (GaussianHarmonicLogarithmName.sample (var 0) (var 1) (var 2) : PTm 3) with
      [.eqRefl u,.eqRefl T,(LeanProofs.IPRA.AnalyticNumberTheory.Order.pw_one_base W).eqSymm]
      using [GaussianHarmonicLogarithmName.sample]
  have withC := distance_mul_left hW hu cB (distance_congr align.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) diag)
  have middle := distance_radius_mono _ _ _ _ two U (positive_product _ _ hW hu) hp
    (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (two*W) grow)) withC
  have second := distance_congr (.eqRefl _) (reference_rebase u E W hW) (.eqRefl _) (.eqRefl _) middle
  have regular := GaussianHarmonicLogarithmName.name_regular one E (.andI (le_refl one) hE)
  have third := GaussianRationalDistanceOrder.distance_two_errors _ _ _ _ _ hu hp hp grow (le_refl _)
    (GaussianNameEquivalence.point_at GaussianHarmonicLogarithmName.nameF (GaussianHarmonicLogarithmName.data one E) u p regular)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hp (distance_triangle_same _ _ _ _ _ _ hp first second) third)

private theorem reference_log_cross (E W : PTm n) (hE : Γ ⊢[PRAAx] le one E) (hW : Γ ⊢[PRAAx] le one W) :
    Γ ⊢[PRAAx] crossEquivalent powerExponentF GaussianPositiveRationalLogarithm.logF
      (powerExponentData (reference W) W (pw E W) one) (GaussianPositiveRationalLogarithm.data one E) := by
  let T := pw E W
  have hT : Γ ⊢[PRAAx] le one T := pw_one_le hE W
  have f := power_exponent_regular (reference W) W T one (.andI hW (.andI hT (le_refl one)))
  have g := GaussianHarmonicLogarithmName.name_regular one E (.andI (le_refl one) hE)
  have together : Γ ⊢[PRAAx] crossEquivalent powerExponentF GaussianHarmonicLogarithmName.nameF
      (powerExponentData (reference W) W T one) (GaussianHarmonicLogarithmName.data one E) := by
    apply GaussianNameRingLaws.equivalent_of_envelope _ _ _ _ (num 6) f g
    refine .allI ?_
    have exact := reference_log_diagonal (var 0) (Syn.shift E) (Syn.shift W) (Order.shift_one_le hE) (Order.shift_one_le hW)
    simpa [GaussianValueNormalizerExtensionality.rawDiagonal,Syn.shift,T,pw,GaussianHarmonicLogarithmName.sample] using exact
  exact cross_trans _ _ _ _ _ _ together
    (cross_symm _ _ _ _ (cross_original one E (.andI (le_refl one) hE)))

theorem reference_power (E W : PTm n) (hE : Γ ⊢[PRAAx] le one E) (hW : Γ ⊢[PRAAx] le one W) :
    Γ ⊢[PRAAx] crossEquivalent powerF constantF (powerData (reference W) W (pw E W) one) (radiusPoint one E) := by
  let T := pw E W
  have pow := power_input (reference W) W T one (.andI hW (.andI (pw_one_le hE W) (le_refl one)))
  have frac := GaussianPositiveRationalLogarithm.exponential_input one E (.andI (le_refl one) hE)
  have align := GaussianExponentialRadiusIndependence.independent_radii_proper powerExponentF GaussianPositiveRationalLogarithm.logF
    (powerRadius (reference W) W T one) (GaussianPositiveRationalLogarithm.radius one E)
    (powerExponentData (reference W) W T one) (GaussianPositiveRationalLogarithm.data one E) pow frac (reference_log_cross E W hE hW)
  have named := GaussianPositiveRationalLogarithm.exponential_fraction one E (.andI (le_refl one) hE)
  have fixed := GaussianSignedNameExponentialOrder.constant_equal_cross _ _
    (GaussianEulerDecayFactorBounds.fraction_is_radius_point one E hE)
  exact cross_trans _ _ _ _ _ _ align (cross_trans _ _ _ _ _ _ named fixed)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderMellinDecayBenchmark
