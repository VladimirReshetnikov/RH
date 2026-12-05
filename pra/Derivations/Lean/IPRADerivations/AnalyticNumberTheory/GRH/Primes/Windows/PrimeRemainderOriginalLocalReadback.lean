import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderOriginalLocalTail
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPhysicalLocalReadback
import IPRADerivations.Analysis.Euler.Integration.Incomplete.IntegerValues.GaussianEulerIncompleteFactorialDenominator

/-! Read back the scheduled principal and retained canceled jets on the
same physical mesh, including the factor of the physical displacement. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderOriginalLocalReadback

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalPoleCollar (polePoint)
open GaussianDominantPairAlgebra (radiusPoint radius_congr)
open GaussianEulerIncompleteFactorialDenominator (radius_rescale)
open GaussianRationalHorner (evaluate positive_product qadd qmul qzero)
open GaussianRationalHornerDerivative (prefixF)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (qsub)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr)
open GaussianRationalTranslation (evaluate_congr)
open GeneratedExponentTables (count)
open PrimeRemainderCenteredQuotient (shiftedDenominator)
open PrimeRemainderOriginalGermJet (principalStage principalThreshold retainedThreshold)
open PrimeRemainderOriginalLocalTail (principalLocalJet retainedLocalJet)
open PrimeRemainderPhysicalGermScale (normalizedSample)
open PrimeRemainderPhysicalLocalReadback
  (local_sample_factor principal_local_sample_values retained_local_sample_values)
open PrimeRemainderPhysicalLocalTail (fineThreshold physicalPoint)
open PrimeRemainderPoleDerivativeChart (principalNumerator principalDenominator principalPairCap
  principal_pair_coefficients principal_denominator_floor principal_sample_values
  retainedNumerator retainedDenominator retainedPairCap retained_pair_coefficients retained_sample_values
  slope_length value_length)
open QuarticTaylorBudgets (coefficientPrecisionFor termCountFor)
open RetainedTaylorEvaluationName (clock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original chart observation after the division by (1+t) and
subtraction of the value at the pole-centered chart origin. -/
def canceledObservation (C J t : PTm n) : PTm n :=
  let z := polePoint J
  let w := qadd z t
  qsub (quotient (GaussianRationalHornerDerivative.evaluate C w) (shiftedDenominator t (evaluate C w)))
    (quotient (GaussianRationalHornerDerivative.evaluate C z) (evaluate C z))

private theorem quotient_congr {x x' y y' : PTm n}
    (hx : Γ ⊢[PRAAx] x ≐ x') (hy : Γ ⊢[PRAAx] y ≐ y') :
    Γ ⊢[PRAAx] quotient x y ≐ quotient x' y' := by
  exact qmul_congr hx (show Γ ⊢[PRAAx] GaussianRationalReciprocal.reciprocal y ≐
    GaussianRationalReciprocal.reciprocal y' by
    ipra_congr (GaussianRationalReciprocal.reciprocal (var 0) : PTm 1) with [hy]
      using [GaussianRationalReciprocal.subst_reciprocal])

private theorem radius_zero (D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] radiusPoint zero D ≐ qzero :=
  (radius_congr (zero_mul D).eqSymm (one_mul D).eqSymm).eqTrans
    (radius_rescale zero one D (le_refl one) hD)

private theorem origin_query (B a : PTm n) (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] normalizedSample B a zero ≐ qzero :=
  (radius_congr (zero_mul B) (.eqRefl _)).eqTrans (radius_zero _ (pw_one_le ha (num 3)))

private theorem origin_vertex (J a : PTm n) (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] qadd (polePoint J) (radiusPoint zero (pw a (num 3))) ≐ polePoint J := by
  have h : Γ ⊢[PRAAx] GaussianRationalHorner.canonical (QuadraticRightBoxGrid.centeredVertex J one zero one zero) :=
    GaussianRationalHorner.canonical_pair _ _
      (RationalNormalForm.normalize_well_formed _ _ (le_refl one))
      (RationalNormalForm.normalize_well_formed _ _ (le_refl one))
  have hp : Γ ⊢[PRAAx] GaussianRationalHorner.canonical (polePoint J) :=
    GaussianRationalHorner.canonical_congr (PrimeRemainderChartCenter.pole_point_eq_vertex J) h
  exact (qadd_congr (.eqRefl _) (radius_zero _ (pw_one_le ha (num 3)))).eqTrans
    (GaussianReciprocalHorner.qadd_zero_right _ hp)

private theorem origin_observation (P Q C J B a : PTm n)
    (ha : Γ ⊢[PRAAx] le one a)
    (h : let x := qadd (polePoint J) (radiusPoint zero (pw a (num 3)))
      Γ ⊢[PRAAx] (evaluate P (normalizedSample B a zero) ≐ GaussianRationalHornerDerivative.evaluate C x) ⋏
        (evaluate Q (normalizedSample B a zero) ≐ evaluate C x)) :
    Γ ⊢[PRAAx] quotient (evaluate P qzero) (evaluate Q qzero) ≐
      quotient (GaussianRationalHornerDerivative.evaluate C (polePoint J)) (evaluate C (polePoint J)) := by
  have e := origin_vertex J a ha
  have r := (origin_query B a ha).eqSymm
  exact quotient_congr ((evaluate_congr (.eqRefl P) r).eqTrans (h.andE₁.eqTrans
    (congrAp3 prefixF (.eqRefl _) (.eqRefl C) e)))
    ((evaluate_congr (.eqRefl Q) r).eqTrans (h.andE₂.eqTrans (evaluate_congr (.eqRefl C) e)))

/-- Multiplying the actual scheduled principal germ by the physical
displacement gives its canceled original chart observation. -/
theorem principal_local_readback (q J L a g S j K : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (ha : Γ ⊢[PRAAx] le one a) (hS : Γ ⊢[PRAAx] le one S)
    (centerPay : Γ ⊢[PRAAx] le (two*(g*principalThreshold q J)) (pw a (num 3)))
    (finePay : Γ ⊢[PRAAx] le (j*fineThreshold (principalPairCap q J) (num 8*q) (num 16)) S) :
    let C := PrincipalTaylorSplit.source q J (principalStage q J L)
    let t := physicalPoint a g S j
    Γ ⊢[PRAAx] qmul t (principalLocalJet q J L a g S j K) ≐ canceledObservation C J t := by
  intro C t
  let k := principalStage q J L
  let d := pred (termCountFor q J k)
  let P := principalNumerator q J k
  let Q := principalDenominator q J k
  let D := num 8*q
  have hD := positive_product (num 8) q (Common.one_le_succ (num 7)) hq
  have hFloor : Γ ⊢[PRAAx] lower (evaluate Q qzero) one D :=
    PrincipalRawPoleSample.lower_weaken _ one D (num 3) D hD hD
      (Common.mul_le_mul (Common.one_le_succ (num 2)) (le_refl D)) (principal_denominator_floor q J L hq hL)
  have caps := principal_pair_coefficients q J k hq
  have factor := local_sample_factor P Q (pred d) d (num 16) a g S j (principalPairCap q J) D K
    (slope_length _ _ _) (value_length _ _) caps.andE₂ (Common.one_le_succ (num 15)) ha hS hD hFloor
    centerPay finePay
  have atNode := principal_local_sample_values q J k a g S j ha hS
  have center := origin_observation P Q C J (num 16) a ha (principal_sample_values q J k a zero ha)
  exact factor.eqTrans (qsub_congr
    (quotient_congr atNode.andE₁ (qmul_congr (.eqRefl _) atNode.andE₂)) center)

/-- The retained version uses the original named coefficient clock,
including the denominator floor certified at that clock. -/
theorem retained_local_readback (q o J s a g S j K : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hs : Γ ⊢[PRAAx] le (RetainedAxisCenter.centerClock q o J) s)
    (ha : Γ ⊢[PRAAx] le one a) (hS : Γ ⊢[PRAAx] le one S)
    (centerPay : Γ ⊢[PRAAx] le (two*(g*retainedThreshold q J)) (pw a (num 3)))
    (finePay : Γ ⊢[PRAAx] le (j*fineThreshold (retainedPairCap q J) (RetainedAxisCenter.centerDenominator q J) (num 256)) S) :
    let C := PrimeRemainderChartCenter.retainedTable s q o J
    let t := physicalPoint a g S j
    Γ ⊢[PRAAx] qmul t (retainedLocalJet q o J s a g S j K) ≐ canceledObservation C J t := by
  intro C t
  let k := clock s
  let v := coefficientPrecisionFor q J k
  let d := pred (termCountFor q J k)
  let P := retainedNumerator q o J k v
  let Q := retainedDenominator q o J k v
  let D := RetainedAxisCenter.centerDenominator q J
  have hD := RetainedAxisCenter.denominator_positive (Γ := Γ) q J
  have hFloor := PrimeRemainderOriginalGermJet.retained_named_denominator_floor q o J s hq ho hs
  have caps := retained_pair_coefficients q o J k v hq ho (RetainedTaylorOuterBudget.cycle_floor_le_coefficient_precision q J k)
  have factor := local_sample_factor P Q (pred d) d (num 256) a g S j (retainedPairCap q J) D K
    (slope_length _ _ _) (value_length _ _) caps.andE₂ (Common.one_le_succ (num 255)) ha hS hD hFloor
    centerPay finePay
  have atNode := retained_local_sample_values q o J k v a g S j ha hS
  have center := origin_observation P Q C J (num 256) a ha (retained_sample_values q o J k v a zero ha)
  exact factor.eqTrans (qsub_congr
    (quotient_congr atNode.andE₁ (qmul_congr (.eqRefl _) atNode.andE₂)) center)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderOriginalLocalReadback
