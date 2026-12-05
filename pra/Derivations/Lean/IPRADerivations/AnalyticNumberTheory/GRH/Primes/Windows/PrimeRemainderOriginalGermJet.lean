import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPoleDerivativeChart
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPhysicalGermSample
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedAxisCenter

/-! The original principal and retained finite chart germs at every
physical cubic-mesh numerator. Their exact observations and derivative
bounds use the paid center margins. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderOriginalGermJet

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate canonical qzero qmul qadd positive_product)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalReciprocal (reciprocal subst_reciprocal)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr qmul_zero_right)
open GaussianDominantPairAlgebra (radiusPoint)
open PrimeRemainderPhysicalGermScale (scaledJetAt normalizedSample meshThreshold scaledCap)
open PrimeRemainderPhysicalGermSample (scaled_jet_zero_at_threshold)
open PrimeRemainderCenteredQuotient (shiftedDenominator)
open PrimeRemainderPoleDerivativeChart (slopeChart slope_evaluation slope_length valueChart value_length
  principalNumerator principalDenominator principalPairCap principal_pair_coefficients principal_sample_values
  principal_denominator_floor retainedNumerator retainedDenominator retainedPairCap retained_pair_coefficients
  retained_sample_values retained_denominator_center)
open PrimeRemainderChartCenter (scheduled_degree_positive constant_at_one retained_center_readback pole_point_eq_vertex)
open PrimeRemainderOriginalChartNormalization (principalChart retainedChart)
open PrimeRemainderNormalizedChart (physicalChart physical_chart_length)
open CountedDiskPrincipalPoleCollar (polePoint)
open PrincipalTaylorSplit (source source_length)
open PrincipalRawPoleSample (lower_weaken)
open RetainedTaylorEvaluationName (clock)
open QuarticTaylorBudgets (termCountFor coefficientPrecisionFor)
open RetainedTaylorHornerRefinement (tableAt)
open GeneratedExponentTables (count)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem quotient_congr {p p' q q' : PTm n}
    (hp : Γ ⊢[PRAAx] p ≐ p') (hq : Γ ⊢[PRAAx] q ≐ q') :
    Γ ⊢[PRAAx] quotient p q ≐ quotient p' q' := by
  have iv : Γ ⊢[PRAAx] reciprocal q ≐ reciprocal q' := by
    ipra_congr (reciprocal (var 0) : PTm 1) with [hq] using [subst_reciprocal]
  exact qmul_congr hp iv

private theorem center_pair (C d z p B : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ succ d)
    (hd : Γ ⊢[PRAAx] le one d) (hB : Γ ⊢[PRAAx] le one B) (hz : Γ ⊢[PRAAx] canonical z) :
    let T := physicalChart C d z p B
    Γ ⊢[PRAAx] (evaluate (slopeChart T d B) qzero ≐ GaussianRationalHornerDerivative.evaluate C z) ⋏
      (evaluate (valueChart T d) qzero ≐ evaluate C z) := by
  intro T
  have len : Γ ⊢[PRAAx] length T ≐ succ d := physical_chart_length C d z p B
  have h := PrimeRemainderChartDerivativeTransport.physical_chart_slope C d z p B qzero hC hd hB hz
    GaussianRationalSyntheticDivision.qzero_canonical
  have t := qmul_zero_right (Γ := Γ) (radiusPoint one two)
  have r : Γ ⊢[PRAAx] qadd z (qmul (radiusPoint one B) qzero) ≐ z :=
    (qadd_congr (.eqRefl z) (qmul_zero_right _)).eqTrans (GaussianRationalLinearProduct.qadd_zero_right z hz)
  have ds : Γ ⊢[PRAAx] evaluate (slopeChart T d B) qzero ≐ GaussianRationalHornerDerivative.evaluate C z :=
    (slope_evaluation T d B qzero len hd).eqTrans
      ((qmul_congr (.eqRefl _) (congrAp3 GaussianRationalHornerDerivative.prefixF (.eqRefl (length T)) (.eqRefl T) t)).eqTrans
        (h.eqTrans (congrAp3 GaussianRationalHornerDerivative.prefixF (.eqRefl (length C)) (.eqRefl C) r)))
  have v : Γ ⊢[PRAAx] evaluate (valueChart T d) qzero ≐ evaluate C z :=
    (PrimeRemainderPoleDerivativeChart.value_evaluation T d qzero len).eqTrans
      ((GaussianRationalTranslation.evaluate_congr (.eqRefl T) t).eqTrans
        (PrimeRemainderNormalizedChart.physical_chart_center C d z p B hC hB hz))
  exact .andI ds v

private theorem pole_canonical (J : PTm n) : Γ ⊢[PRAAx] canonical (polePoint J) := by
  have hs : Γ ⊢[PRAAx] canonical (QuadraticRightBoxGrid.centeredVertex J one zero one zero) :=
    GaussianRationalHorner.canonical_pair _ _ (RationalNormalForm.normalize_well_formed _ _ (le_refl one))
      (RationalNormalForm.normalize_well_formed _ _ (le_refl one))
  exact GaussianRationalHorner.canonical_congr (pole_point_eq_vertex J) hs

def principalStage (q J L : PTm n) : PTm n :=
  succ (CountedDiskPrincipalSplitChart.reportSplitStage q J L)

def principalJet (q J L a g K e : PTm n) : PTm n :=
  let k := principalStage q J L
  let d := pred (termCountFor q J k)
  scaledJetAt (principalNumerator q J k) (principalDenominator q J k) (pred d) d
    (num 16) (normalizedSample (num 16) a g) K e

def principalThreshold (q J : PTm n) : PTm n := meshThreshold (principalPairCap q J) (num 8*q) (num 16)

private theorem principal_floor_unit (q J L : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hL : Γ ⊢[PRAAx] le (num 8) L) :
    Γ ⊢[PRAAx] lower (evaluate (principalDenominator q J (principalStage q J L)) qzero) one (num 8*q) := by
  let D := num 8*q
  have hD := positive_product (num 8) q (Common.one_le_succ (num 7)) hq
  exact lower_weaken _ one D (num 3) D hD hD
    (Common.mul_le_mul (Common.one_le_succ (num 2)) (le_refl D)) (principal_denominator_floor q J L hq hL)

/-- All orders of the actual principal finite chart germ have the
physical derivative cap on the cubic mesh. -/
theorem principal_jet_bound (q J L a g K e : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hL : Γ ⊢[PRAAx] le (num 8) L) (ha : Γ ⊢[PRAAx] le one a)
    (ht : Γ ⊢[PRAAx] le (g*principalThreshold q J) (pw a (num 3))) (he : Γ ⊢[PRAAx] le e K) :
    Γ ⊢[PRAAx] bounded (principalJet q J L a g K e)
      (scaledCap (principalPairCap q J) (num 8*q) (num 16) K e) one := by
  let k := principalStage q J L
  let d := pred (termCountFor q J k)
  have pair := principal_pair_coefficients q J k hq
  exact PrimeRemainderPhysicalGermScale.scaled_jet_sample_bound (principalNumerator q J k) (principalDenominator q J k)
    (pred d) d (num 16) a g (principalPairCap q J) (num 8*q) K e
    (slope_length _ _ _) (value_length _ _) pair.andE₁ pair.andE₂ (Common.one_le_succ (num 15)) ha
    (positive_product (num 8) q (Common.one_le_succ (num 7)) hq) (principal_floor_unit q J L hq hL) ht he

/-- The actual compensated order-zero principal jet recovers the original
finite logarithmic derivative quotient after the physical shift. -/
theorem principal_zero_readback (q J L a g K : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hL : Γ ⊢[PRAAx] le (num 8) L) (ha : Γ ⊢[PRAAx] le one a)
    (ht : Γ ⊢[PRAAx] le (g*principalThreshold q J) (pw a (num 3))) :
    let C := source q J (principalStage q J L)
    let t := radiusPoint g (pw a (num 3))
    let z := polePoint J
    let x := qadd z t
    Γ ⊢[PRAAx] qmul t (principalJet q J L a g K zero) ≐
      qsub (quotient (GaussianRationalHornerDerivative.evaluate C x) (shiftedDenominator t (evaluate C x)))
        (quotient (GaussianRationalHornerDerivative.evaluate C z) (evaluate C z)) := by
  intro C t z x
  let k := principalStage q J L
  let d := pred (termCountFor q J k)
  let PN := principalNumerator q J k
  let QN := principalDenominator q J k
  have pair := principal_pair_coefficients q J k hq
  have step := scaled_jet_zero_at_threshold PN QN (pred d) d (num 16) a g K (principalPairCap q J) (num 8*q)
    (slope_length _ _ _) (value_length _ _) pair.andE₂ (positive_product (num 8) q (Common.one_le_succ (num 7)) hq)
    (Common.one_le_succ (num 15)) ha (principal_floor_unit q J L hq hL) ht
  have atU := principal_sample_values q J k a g ha
  have at0 := center_pair (Γ := Γ) C d z (PrincipalRightUniformDerivative.innerNumerator J) (num 8)
    (source_length q J k) (scheduled_degree_positive q J k) (Common.one_le_succ (num 7)) (pole_canonical J)
  exact step.eqTrans (qsub_congr (quotient_congr atU.andE₁ (qmul_congr (.eqRefl _) atU.andE₂))
    (quotient_congr at0.andE₁ at0.andE₂))

def retainedJet (q o J s a g K e : PTm n) : PTm n :=
  let k := clock s
  let s' := coefficientPrecisionFor q J k
  let d := pred (termCountFor q J k)
  scaledJetAt (retainedNumerator q o J k s') (retainedDenominator q o J k s') (pred d) d
    (num 256) (normalizedSample (num 256) a g) K e

def retainedThreshold (q J : PTm n) : PTm n :=
  meshThreshold (retainedPairCap q J) (RetainedAxisCenter.centerDenominator q J) (num 256)

theorem retained_named_denominator_floor (q o J s : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hs : Γ ⊢[PRAAx] le (RetainedAxisCenter.centerClock q o J) s) :
    let k := clock s
    let s' := coefficientPrecisionFor q J k
    Γ ⊢[PRAAx] lower (evaluate (retainedDenominator q o J k s') qzero) one (RetainedAxisCenter.centerDenominator q J) := by
  intro k s'
  let C := PrimeRemainderChartCenter.retainedTable s q o J
  let d := pred (termCountFor q J k)
  let D := RetainedAxisCenter.centerDenominator q J
  let L := RetainedEulerCenterReadback.lipschitz q J
  let v := RetainedEulerCenterReadback.center s q o J one zero zero
  have sourceFloor : Γ ⊢[PRAAx] lower v L D := RetainedAxisCenter.center_lower q o J s hq ho hs
  have hD := RetainedAxisCenter.denominator_positive (Γ := Γ) q J
  have hL : Γ ⊢[PRAAx] le one L := le_add_right _ _
  have qFloor := lower_weaken v one D L D hD hD (Common.mul_le_mul hL (le_refl D)) sourceFloor
  have e : Γ ⊢[PRAAx] evaluate (retainedDenominator q o J k s') qzero ≐ v :=
    (retained_denominator_center q o J k s').eqTrans
      ((constant_at_one C d J).eqSymm.eqTrans (retained_center_readback s q o J))
  exact lower_congr e.eqSymm (.eqRefl _) (.eqRefl _) qFloor

/-- The retained bound uses the exact original Taylor schedule and its
branch-free real-center margin. -/
theorem retained_jet_bound (q o J s a g K e : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hs : Γ ⊢[PRAAx] le (RetainedAxisCenter.centerClock q o J) s) (ha : Γ ⊢[PRAAx] le one a)
    (ht : Γ ⊢[PRAAx] le (g*retainedThreshold q J) (pw a (num 3))) (he : Γ ⊢[PRAAx] le e K) :
    Γ ⊢[PRAAx] bounded (retainedJet q o J s a g K e)
      (scaledCap (retainedPairCap q J) (RetainedAxisCenter.centerDenominator q J) (num 256) K e) one := by
  let k := clock s
  let s' := coefficientPrecisionFor q J k
  let d := pred (termCountFor q J k)
  have pair := retained_pair_coefficients q o J k s' hq ho (RetainedTaylorOuterBudget.cycle_floor_le_coefficient_precision q J k)
  exact PrimeRemainderPhysicalGermScale.scaled_jet_sample_bound (retainedNumerator q o J k s') (retainedDenominator q o J k s')
    (pred d) d (num 256) a g (retainedPairCap q J) (RetainedAxisCenter.centerDenominator q J) K e
    (slope_length _ _ _) (value_length _ _) pair.andE₁ pair.andE₂ (Common.one_le_succ (num 255)) ha
    (RetainedAxisCenter.denominator_positive q J) (retained_named_denominator_floor q o J s hq ho hs) ht he

/-- The retained compensated order-zero jet recovers the original finite
logarithmic derivative quotient at the physical cubic-mesh point. -/
theorem retained_zero_readback (q o J s a g K : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hs : Γ ⊢[PRAAx] le (RetainedAxisCenter.centerClock q o J) s) (ha : Γ ⊢[PRAAx] le one a)
    (ht : Γ ⊢[PRAAx] le (g*retainedThreshold q J) (pw a (num 3))) :
    let C := PrimeRemainderChartCenter.retainedTable s q o J
    let t := radiusPoint g (pw a (num 3))
    let z := polePoint J
    let x := qadd z t
    Γ ⊢[PRAAx] qmul t (retainedJet q o J s a g K zero) ≐
      qsub (quotient (GaussianRationalHornerDerivative.evaluate C x) (shiftedDenominator t (evaluate C x)))
        (quotient (GaussianRationalHornerDerivative.evaluate C z) (evaluate C z)) := by
  intro C t z x
  let k := clock s
  let s' := coefficientPrecisionFor q J k
  let d := pred (termCountFor q J k)
  let D := RetainedAxisCenter.centerDenominator q J
  let PN := retainedNumerator q o J k s'
  let QN := retainedDenominator q o J k s'
  have pair := retained_pair_coefficients q o J k s' hq ho (RetainedTaylorOuterBudget.cycle_floor_le_coefficient_precision q J k)
  have step := scaled_jet_zero_at_threshold PN QN (pred d) d (num 256) a g K (retainedPairCap q J) D
    (slope_length _ _ _) (value_length _ _) pair.andE₂ (RetainedAxisCenter.denominator_positive q J)
    (Common.one_le_succ (num 255)) ha (retained_named_denominator_floor q o J s hq ho hs) ht
  have atU := retained_sample_values q o J k s' a g ha
  have len : Γ ⊢[PRAAx] length C ≐ succ d := PrimeRemainderChartCenter.retained_length s q o J
  have at0 := center_pair (Γ := Γ) C d z (RetainedTaylorDegreeBudget.innerNumerator J) (num 128) len
    (scheduled_degree_positive q J k) (Common.one_le_succ (num 127)) (pole_canonical J)
  exact step.eqTrans (qsub_congr (quotient_congr atU.andE₁ (qmul_congr (.eqRefl _) atU.andE₂))
    (quotient_congr at0.andE₁ at0.andE₂))


theorem principal_jet_bound_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 7
    (le one (var 0) ⋏ le (num 8) (var 2) ⋏ le one (var 3) ⋏
      le (var 4*principalThreshold (var 0) (var 1)) (pw (var 3) (num 3)) ⋏ le (var 6) (var 5) ⟶
      bounded (principalJet (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6))
        (scaledCap (principalPairCap (var 0) (var 1)) (num 8*var 0) (num 16) (var 5) (var 6)) one) :=
  closeUniv 7 (.impI (principal_jet_bound _ _ _ _ _ _ _
    Prf.hyp0.andE₁ Prf.hyp0.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₂.andE₂))

theorem retained_jet_bound_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 8
    ((var 0 ≐ succ (pred (var 0))) ⋏ lt (var 1) (count (var 0)) ⋏
      le (RetainedAxisCenter.centerClock (var 0) (var 1) (var 2)) (var 3) ⋏ le one (var 4) ⋏
      le (var 5*retainedThreshold (var 0) (var 2)) (pw (var 4) (num 3)) ⋏ le (var 7) (var 6) ⟶
      bounded (retainedJet (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7))
        (scaledCap (retainedPairCap (var 0) (var 2)) (RetainedAxisCenter.centerDenominator (var 0) (var 2))
          (num 256) (var 6) (var 7)) one) :=
  closeUniv 8 (.impI (retained_jet_bound _ _ _ _ _ _ _ _
    Prf.hyp0.andE₁ Prf.hyp0.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₂))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderOriginalGermJet
