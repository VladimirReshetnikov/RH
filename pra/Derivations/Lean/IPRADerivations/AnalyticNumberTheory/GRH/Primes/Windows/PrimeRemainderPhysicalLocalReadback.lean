import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPhysicalLocalTail
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPhysicalGermSample
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPoleDerivativeChart

/-! Exact original numerator, denominator, and canceled observation at the
independently spaced physical samples around a positive center. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPhysicalLocalReadback

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (qadd qmul qzero canonical evaluate positive_product)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalLowerBounds (lower)
open GaussianRationalReciprocal (reciprocal subst_reciprocal)
open GaussianRationalPolynomialDilation (dilated_length)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalTranslation (evaluate_congr)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_multiply radius_congr)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianEuclideanResidualRadius (coefficientBounds)
open PrimeRemainderGermDerivative (coefficientCap)
open PrimeRemainderShiftedQuotientJet (shiftDenominator)
open PrimeRemainderLocalQuotientTail (localThreshold)
open PrimeRemainderPhysicalGermScale (normalizedSample scaledJetAt scaled_jet_zero_value meshThreshold scaled_value_factor)
open PrimeRemainderPhysicalGermSample (point_margins)
open PrimeRemainderPhysicalLocalTail (normalizedLocalPoint physicalPoint physical_point_readback fineThreshold)
open PrimeRemainderCenteredQuotient (shiftedDenominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem quotient_congr {a a' b b' : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] quotient a b ≐ quotient a' b' := by
  have r : Γ ⊢[PRAAx] reciprocal b ≐ reciprocal b' := by
    ipra_congr (reciprocal (var 0) : PTm 1) with [hb] using [subst_reciprocal]
  exact qmul_congr ha r

private theorem reserved_query_bound (B a g S j M D : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hS : Γ ⊢[PRAAx] le one S) (hD : Γ ⊢[PRAAx] le one D)
    (centerPay : Γ ⊢[PRAAx] le (two*(g*meshThreshold M D B)) (pw a (num 3)))
    (finePay : Γ ⊢[PRAAx] le (j*fineThreshold M D B) S) :
    Γ ⊢[PRAAx] bounded (normalizedLocalPoint B a g S j) one (shiftDenominator (coefficientCap (M+M)) (D*D)) := by
  let A := coefficientCap (M+M)
  let D0 := D*D
  let H := shiftDenominator A D0
  let F := localThreshold A (two*D0)
  let L := pw a (num 3)
  let u := normalizedSample B a g
  let v := radiusPoint (j*B) S
  have h2 : Γ ⊢[PRAAx] le one two := Common.one_le_succ one
  have hD0 := positive_product D D hD hD
  have hH : Γ ⊢[PRAAx] le one H :=
    positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 7)) hD0) (Common.one_le_succ _)
  have h2H := positive_product two H h2 hH
  have hL := pw_one_le ha (num 3)
  have hF : Γ ⊢[PRAAx] le H F := by
    have d0 : Γ ⊢[PRAAx] le D0 (two*D0) := le_congr (one_mul _) (.eqRefl _) (Common.mul_le_mul h2 (le_refl _))
    have a0 : Γ ⊢[PRAAx] le A (A*two) := le_congr (Common.mul_one_right _) (.eqRefl _) (Common.mul_le_mul (le_refl _) h2)
    exact Common.mul_le_mul (Common.mul_le_mul (le_refl (num 8)) d0) ((succ_monus_succ _ _).eqTrans a0)
  have hU : Γ ⊢[PRAAx] le ((g*B)*(two*H)) (one*L) :=
    le_congr (by dsimp only [meshThreshold,H,A,D0]; ipra_ring) (one_mul L).eqSymm centerPay
  have hV : Γ ⊢[PRAAx] le ((j*B)*(two*H)) (one*S) :=
    le_congr (by ipra_ring : Γ ⊢[PRAAx] (j*(two*B))*H ≐ (j*B)*(two*H)) (one_mul S).eqSymm
      (le_trans (Common.mul_le_mul (le_refl (j*(two*B))) hF)
        (le_congr (mul_assoc j (two*B) F).eqSymm (.eqRefl _) finePay))
  have ub : Γ ⊢[PRAAx] bounded u one (two*H) := bounded_radius_mono _ _ _ _ _ hL h2H hU (radius_bounded _ _ hL)
  have vb : Γ ⊢[PRAAx] bounded v one (two*H) := bounded_radius_mono _ _ _ _ _ hS h2H hV (radius_bounded _ _ hS)
  exact bounded_radius_mono _ _ _ _ _ h2H hH (le_of_eq_add (d := zero) (by ipra_ring))
    (GaussianRationalPowerDifference.bounded_sum_same u v one one (two*H) h2H ub vb)

/-- The paid local sample of the computed germ recovers the original
centered quotient difference at physical offset g/a³+j/S. -/
theorem local_sample_factor (P Q dP dQ B a g S j M D K : PTm n)
    (lp : Γ ⊢[PRAAx] length P ≐ succ dP) (lq : Γ ⊢[PRAAx] length Q ≐ succ dQ)
    (hq : Γ ⊢[PRAAx] coefficientBounds Q M)
    (hB : Γ ⊢[PRAAx] le one B) (ha : Γ ⊢[PRAAx] le one a) (hS : Γ ⊢[PRAAx] le one S)
    (hD : Γ ⊢[PRAAx] le one D) (h0 : Γ ⊢[PRAAx] lower (evaluate Q qzero) one D)
    (centerPay : Γ ⊢[PRAAx] le (two*(g*meshThreshold M D B)) (pw a (num 3)))
    (finePay : Γ ⊢[PRAAx] le (j*fineThreshold M D B) S) :
    let u := normalizedLocalPoint B a g S j
    let t := physicalPoint a g S j
    Γ ⊢[PRAAx] qmul t (scaledJetAt P Q dP dQ B u K zero) ≐
      qsub (quotient (evaluate P u) (shiftedDenominator t (evaluate Q u)))
        (quotient (evaluate P qzero) (evaluate Q qzero)) := by
  intro u t
  have hu : Γ ⊢[PRAAx] canonical u := GaussianRationalHorner.qadd_canonical _ _
  have ub := reserved_query_bound B a g S j M D ha hS hD centerPay finePay
  have margins := point_margins Q dQ B u M D lq hq hD hB hu h0 ub
  have hV := positive_product (num 8) D (Common.one_le_succ (num 7)) hD
  have f := scaled_value_factor P Q dP dQ B u (num 4) (num 8*D) D lp lq hB hu
    (Common.one_le_succ (num 3)) hV hD margins.andE₁ margins.andE₂ h0
  have exactPoint := physical_point_readback B a g S j hB ha hS
  have qAt : Γ ⊢[PRAAx] shiftedDenominator (qmul (radiusPoint one B) u) (evaluate Q u) ≐
      shiftedDenominator t (evaluate Q u) :=
    qmul_congr (qadd_congr (.eqRefl _) exactPoint) (.eqRefl _)
  exact (qmul_congr exactPoint.eqSymm (scaled_jet_zero_value P Q dP dQ B u K)).eqTrans
    (f.eqTrans (qsub_congr (quotient_congr (.eqRefl _) qAt) (.eqRefl _)))


open PrimeRemainderNormalizedChart (physicalChart physical_chart_length physical_chart_evaluation)
open PrimeRemainderPoleDerivativeChart
  (slopeChart valueChart slope_evaluation value_evaluation principalNumerator principalDenominator retainedNumerator retainedDenominator)
open QuarticTaylorBudgets (termCountFor)
open PrimeRemainderChartCenter (scheduled_degree_positive pole_point_eq_vertex)
open CountedDiskPrincipalPoleCollar (polePoint)

private theorem local_point_scale_congr {B B' : PTm n} (h : Γ ⊢[PRAAx] B ≐ B') (a g S j : PTm n) :
    Γ ⊢[PRAAx] normalizedLocalPoint B a g S j ≐ normalizedLocalPoint B' a g S j :=
  qadd_congr (radius_congr (congrMul (.eqRefl g) h) (.eqRefl _))
    (radius_congr (congrMul (.eqRefl j) h) (.eqRefl _))

private theorem sample_pair (C d z p B a g S j : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hd : Γ ⊢[PRAAx] le one d)
    (hB : Γ ⊢[PRAAx] le one B) (hz : Γ ⊢[PRAAx] canonical z)
    (ha : Γ ⊢[PRAAx] le one a) (hS : Γ ⊢[PRAAx] le one S) :
    let T := physicalChart C d z p B
    let u := normalizedLocalPoint (two*B) a g S j
    let x := qadd z (physicalPoint a g S j)
    Γ ⊢[PRAAx] (evaluate (slopeChart T d B) u ≐ GaussianRationalHornerDerivative.evaluate C x) ⋏
      (evaluate (valueChart T d) u ≐ evaluate C x) := by
  intro T u x
  let r := radiusPoint one B
  let half : PTm n := radiusPoint one two
  let v := qmul half u
  have h2 : Γ ⊢[PRAAx] le one two := Common.one_le_succ one
  have together : Γ ⊢[PRAAx] qmul r half ≐ radiusPoint one (two*B) :=
    (radius_multiply one B one two hB h2).eqTrans (radius_congr (one_mul _) (mul_comm B two))
  have coord : Γ ⊢[PRAAx] qmul r v ≐ physicalPoint a g S j :=
    (GaussianReciprocalHorner.qmul_associative r half u).eqSymm.eqTrans
      ((qmul_congr together (.eqRefl u)).eqTrans
        (physical_point_readback (two*B) a g S j (positive_product two B h2 hB) ha hS))
  have arg : Γ ⊢[PRAAx] qadd z (qmul r v) ≐ x := qadd_congr (.eqRefl z) coord
  have len : Γ ⊢[PRAAx] length T ≐ succ d := physical_chart_length C d z p B
  have num := slope_evaluation T d B u len hd
  have den := value_evaluation T d u len
  have slope := PrimeRemainderChartDerivativeTransport.physical_chart_slope C d z p B v hC hd hB hz (GaussianRationalHorner.qmul_canonical _ _)
  have val := physical_chart_evaluation C d z p B v hC hB hz
  exact .andI (num.eqTrans (slope.eqTrans
      (congrAp3 GaussianRationalHornerDerivative.prefixF (.eqRefl (length C)) (.eqRefl C) arg)))
    (den.eqTrans (val.eqTrans (evaluate_congr (.eqRefl C) arg)))

private theorem canonical_pole (J : PTm n) : Γ ⊢[PRAAx] canonical (polePoint J) := by
  have hc : Γ ⊢[PRAAx] canonical (QuadraticRightBoxGrid.centeredVertex J one zero one zero) :=
    GaussianRationalHorner.canonical_pair _ _ (RationalNormalForm.normalize_well_formed _ _ (le_refl one))
      (RationalNormalForm.normalize_well_formed _ _ (le_refl one))
  exact GaussianRationalHorner.canonical_congr (pole_point_eq_vertex J) hc

/-- Both concrete principal chart rows read the exact original sample at
s = 1+g/a³+j/S, with no separate phase or magnitude premise. -/
theorem principal_local_sample_values (q J k a g S j : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hS : Γ ⊢[PRAAx] le one S) :
    let u := normalizedLocalPoint (num 16) a g S j
    let C := PrincipalTaylorSplit.source q J k
    let x := qadd (polePoint J) (physicalPoint a g S j)
    Γ ⊢[PRAAx] (evaluate (principalNumerator q J k) u ≐ GaussianRationalHornerDerivative.evaluate C x) ⋏
      (evaluate (principalDenominator q J k) u ≐ evaluate C x) := by
  intro u C x
  let P := principalNumerator q J k
  let Q := principalDenominator q J k
  have e : Γ ⊢[PRAAx] normalizedLocalPoint (two*num 8) a g S j ≐ u :=
    local_point_scale_congr (by ipra_ring) a g S j
  have h := sample_pair C (pred (termCountFor q J k)) (polePoint J) (PrincipalRightUniformDerivative.innerNumerator J)
    (num 8) a g S j (PrincipalTaylorSplit.source_length q J k) (scheduled_degree_positive q J k)
    (Common.one_le_succ (num 7)) (canonical_pole J) ha hS
  exact .andI ((evaluate_congr (.eqRefl P) e.eqSymm).eqTrans h.andE₁)
    ((evaluate_congr (.eqRefl Q) e.eqSymm).eqTrans h.andE₂)

/-- Both concrete retained chart rows read the exact original sample at
s = 1+g/a³+j/S, on the actual scheduled coefficient table. -/
theorem retained_local_sample_values (q o J k s a g S j : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hS : Γ ⊢[PRAAx] le one S) :
    let u := normalizedLocalPoint (num 256) a g S j
    let C := RetainedTaylorHornerRefinement.tableAt q o J k s
    let x := qadd (polePoint J) (physicalPoint a g S j)
    Γ ⊢[PRAAx] (evaluate (retainedNumerator q o J k s) u ≐ GaussianRationalHornerDerivative.evaluate C x) ⋏
      (evaluate (retainedDenominator q o J k s) u ≐ evaluate C x) := by
  intro u C x
  let P := retainedNumerator q o J k s
  let Q := retainedDenominator q o J k s
  let d := pred (termCountFor q J k)
  have e : Γ ⊢[PRAAx] normalizedLocalPoint (two*num 128) a g S j ≐ u :=
    local_point_scale_congr (by ipra_ring) a g S j
  have len : Γ ⊢[PRAAx] length C ≐ succ d := (RetainedTaylorDegreeRefinement.table_length q o J k s).eqTrans
    (Common.pos_of_one_le (QuarticTaylorBudgets.termCountFor_positive q J k))
  have h := sample_pair C d (polePoint J) (RetainedTaylorDegreeBudget.innerNumerator J) (num 128) a g S j len
    (scheduled_degree_positive q J k) (Common.one_le_succ (num 127)) (canonical_pole J) ha hS
  exact .andI ((evaluate_congr (.eqRefl P) e.eqSymm).eqTrans h.andE₁)
    ((evaluate_congr (.eqRefl Q) e.eqSymm).eqTrans h.andE₂)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPhysicalLocalReadback
