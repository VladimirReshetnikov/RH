import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPrincipalRealDerivative
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPrincipalLogDerivative
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerWithError

/-! A cofinal logarithmic quotient for the original regularized
principal Taylor polynomial at variable real points close to the pole. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPrincipalRealLogDerivative

open_ipra
open LeanProofs.IPRA.Analysis
open ChangedLevelGridMesh (centered_vertex_scale subst_centeredVertex)
open ComplexLogarithmRemainder (eval_im_code eval_re_code)
open CountedDiskPrincipalPoleCollar (polePoint stored_pole_lower)
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianDominantPairAlgebra (radius_bounded radiusNumerator radiusPoint radius_represents)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalHorner (canonical canonical_pair canonical_unique evaluate ofGaussian_canonical
  positive_product represents_congr)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalMetric (bounded distanceBounded qsub qsub_canonical qsub_represents)
open GaussianRationalQuotientPerturbation (quotient quotient_distance)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalTranslation (evaluate_congr)
open GaussianRootAlgebra (equal_of_values im_sub re_sub)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedVertexNormSamples (principalValue)
open PrimeRemainderChartCenter (pole_point_eq_vertex)
open PrimeRemainderPrincipalLogDerivative
  (centerValue quotientCost reportLength reportStage report_length_large report_stage_late)
open PrimeRemainderPrincipalRealDerivative (derivative derivativeStage derivatives_at_precision real_query)
open PrincipalRawPoleSample (lower_weaken)
open PrincipalRightUniformDerivative
  (derivativeCap innerNumerator scheduled_derivative_bounded scheduled_distance valueCap)
open PrincipalTaylorActiveRadius (centered_vertex_three_eighths_gap)
open PrincipalTaylorScheduledTable (scheduled_table_at)
open PrincipalTaylorSplit (source)
open PrincipalTaylorStageAgreement (later_at_query queryStage)
open QuadraticRightBoxGrid (centeredVertex)
open RationalNormalForm (normalize_well_formed)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open RetainedReportVertexAgreement (equivalent_inner_radius)
open RightGridVertexTranslation (centered_vertex_inner_disk centered_vertex_represents vertexNumerator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def poleDenominator (q : PTm n) : PTm n := num 8*q

def collarScale (q J : PTm n) : PTm n := poleDenominator q*succ (valueCap q J)

def value (q J k a b : PTm n) : PTm n :=
  evaluate (source q J k) (centeredVertex J b zero a zero)

def logDerivative (q J k a b : PTm n) : PTm n := quotient (derivative q J k b a) (value q J k a b)

theorem center_on_mesh (J b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] polePoint J ≐ centeredVertex J b zero b zero := by
  have read : Γ ⊢[PRAAx] centeredVertex J (one*b) zero (one*b) (zero*b) ≐
      centeredVertex J b zero b zero := by
    ipra_congr (centeredVertex (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl J,one_mul b,.eqRefl zero,one_mul b,(by ipra_ring)] using [subst_centeredVertex]
  exact (pole_point_eq_vertex J).eqTrans
    ((centered_vertex_scale J one zero one zero b (le_refl one) hb).eqTrans read)

private theorem point_canonical (J a b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] canonical (centeredVertex J b zero a zero) :=
  canonical_pair _ _ (normalize_well_formed _ _ hb) (normalize_well_formed _ _ hb)

private theorem point_small (J a b : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] le b a) (h4 : Γ ⊢[PRAAx] le a (num 4*b)) :
    Γ ⊢[PRAAx] bounded (centeredVertex J b zero a zero) (innerNumerator J) (num 8) :=
  centered_vertex_three_eighths_gap J b zero a zero hb
    (le_trans ha (le_congr (one_mul a) (.eqRefl _) (mul_le_mul_right a Common.one_le_two)))
    h4 (zero_le _) (zero_le _)

/-- The chart translation leaves the real displacement exactly m/b. -/
theorem from_pole_increment (J b m : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] qsub (centeredVertex J b zero (b+m) zero) (centeredVertex J b zero b zero) ≐
      radiusPoint m b := by
  let z := centeredVertex J b zero b zero
  let w := centeredVertex J b zero (b+m) zero
  have rep := qsub_represents _ _ _ _ b hb
    (centered_vertex_represents J b zero (b+m) zero hb) (centered_vertex_represents J b zero b zero hb)
  have e : Γ ⊢[PRAAx] GaussianRootAlgebra.equal
      (GaussianRootAlgebra.sub (vertexNumerator J b zero (b+m) zero) (vertexNumerator J b zero b zero))
      (radiusNumerator m) := by
    apply equal_of_values
    · rw [re_sub]
      simp only [vertexNumerator,radiusNumerator,eval_re_code]
      simp only [ZT.toZ,ZT.ofNat]
      try ipra_simps
      ring
    · rw [im_sub]
      simp only [vertexNumerator,radiusNumerator,eval_im_code]
      simp only [ZT.toZ,ZT.ofNat]
      try ipra_simps
      ring
  exact canonical_unique _ _ _ _ (qsub_canonical w z) (ofGaussian_canonical _ _ hb) hb
    (represents_congr (.eqRefl _) e (.eqRefl _) rep) (radius_represents m b hb)

/-- Every original principal report has an explicit floor throughout
the variable rational collar of the pole. -/
theorem report_floor (q J u b m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b)
    (h4 : Γ ⊢[PRAAx] le (b+m) (num 4*b))
    (near : Γ ⊢[PRAAx] le (collarScale q J*m) b) :
    Γ ⊢[PRAAx] lower (value q J (reportStage q J u) (b+m) b) one (poleDenominator q) := by
  let B := poleDenominator q
  let D := collarScale q J
  let z := centeredVertex J b zero b zero
  let w := centeredVertex J b zero (b+m) zero
  let k := reportStage q J u
  have hB : Γ ⊢[PRAAx] le one B := positive_product _ _ (Common.one_le_succ (num 7)) hq
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hB (Common.one_le_succ _)
  have dz : Γ ⊢[PRAAx] distanceBounded w z one D := by
    have pay : Γ ⊢[PRAAx] le (m*D) (one*b) :=
      le_congr (mul_comm _ _) (one_mul _).eqSymm near
    exact bound_congr (from_pole_increment J b m hb).eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_radius_mono _ _ _ _ _ hb hD pay (radius_bounded m b hb))
  have hz : Γ ⊢[PRAAx] le b (num 4*b) :=
    le_congr (one_mul b) (.eqRefl _) (mul_le_mul_right b (Common.one_le_succ (num 3)))
  have dist := scheduled_distance q J k z w D hq (point_small J b b hb (le_refl _) hz)
    (point_small J (b+m) b hb (le_add_right b m) h4) (point_canonical J b b hb)
    (point_canonical J (b+m) b hb) hD dz
  have pay : Γ ⊢[PRAAx] le (valueCap q J*B) (one*D) :=
    le_congr (mul_comm _ _) (one_mul _).eqSymm (mul_le_mul_left B (le_succ_self _))
  have err := distance_symmetric _ _ _ _ hB
    (distance_radius_mono _ _ _ _ one B hD hB pay dist)
  have atPole : Γ ⊢[PRAAx] centerValue q J k ≐ value q J k b b :=
    evaluate_congr (.eqRefl _) (center_on_mesh J b hb)
  have floor : Γ ⊢[PRAAx] lower (value q J k b b) (two+one) B :=
    lower_congr atPole (by ipra_ring) (.eqRefl _)
      (stored_pole_lower q J (reportLength u) hq (report_length_large u))
  exact lower_weaken _ one B two B hB hB (mul_le_mul_right B Common.one_le_two)
    (lower_after_error _ _ two one B (le_refl _) hB floor err)

theorem values_at_later_stages (v q J a b k l : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] le b a) (h4 : Γ ⊢[PRAAx] le a (num 4*b))
    (hk : Γ ⊢[PRAAx] le (queryStage q J v a zero zero) k)
    (hl : Γ ⊢[PRAAx] le (queryStage q J v a zero zero) l) :
    Γ ⊢[PRAAx] distanceBounded (value q J k a b) (value q J l a b) two (unit v) := by
  let x := centeredQuery J a b zero zero b
  have eq := real_query (Γ := Γ) J b a hb
  have left : Γ ⊢[PRAAx] le b (num 32*a) :=
    le_trans ha (le_congr (one_mul a) (.eqRefl _)
      (mul_le_mul_right a (Common.one_le_succ (num 31))))
  have inner : Γ ⊢[PRAAx] bounded x (RetainedTaylorDegreeBudget.innerNumerator J) (num 128) :=
    bound_congr eq.eqSymm (.eqRefl _) (.eqRefl _) (equivalent_inner_radius J _
      (centered_vertex_inner_disk J b zero a zero hb left h4 (zero_le _) (zero_le _)))
  have obs (r : PTm n) (hr : Γ ⊢[PRAAx] le (queryStage q J v a zero zero) r) :=
    later_at_query q J v a b zero zero b r hq hb hb left inner hr
  have read (r : PTm n) : Γ ⊢[PRAAx] principalValue q J r x ≐ value q J r a b :=
    evaluate_congr (scheduled_table_at q J r) eq
  have hU := unit_positive (Γ := Γ) v
  exact distance_congr (read k) (read l) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hU (obs k hk) (distance_symmetric _ _ _ _ hU (obs l hl)))

def quotientClock (s q J a b : PTm n) : PTm n :=
  let v := s+binaryLength (quotientCost q J)
  derivativeStage v q J a b+queryStage q J v a zero zero

/-- Compare the exact original regularized principal logarithmic
quotients at independent later reports on the rational pole collar. -/
theorem logarithmic_derivatives_at_precision (s q J b m r t : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b)
    (h3 : Γ ⊢[PRAAx] le (b+m) (num 3*b))
    (near : Γ ⊢[PRAAx] le (collarScale q J*m) b)
    (hr : Γ ⊢[PRAAx] le (quotientClock s q J (b+m) b) r)
    (ht : Γ ⊢[PRAAx] le (quotientClock s q J (b+m) b) t) :
    Γ ⊢[PRAAx] distanceBounded (logDerivative q J (reportStage q J r) (b+m) b)
      (logDerivative q J (reportStage q J t) (b+m) b) one (unit s) := by
  let a := b+m
  let B := poleDenominator q
  let M := derivativeCap q J
  let C := quotientCost q J
  let v := s+binaryLength C
  let k := reportStage q J r
  let l := reportStage q J t
  let W := quotientClock s q J a b
  have hk : Γ ⊢[PRAAx] le W k := le_trans hr (report_stage_late q J r hq)
  have hl : Γ ⊢[PRAAx] le W l := le_trans ht (report_stage_late q J t hq)
  have hB : Γ ⊢[PRAAx] le one B := positive_product _ _ (Common.one_le_succ (num 7)) hq
  have ha : Γ ⊢[PRAAx] le b a := le_add_right b m
  have h4 : Γ ⊢[PRAAx] le a (num 4*b) :=
    le_trans h3 (mul_le_mul_right b (le_succ_self (num 3)))
  have hU := unit_positive (Γ := Γ) v
  have du := derivatives_at_precision v q J a b k l hq hb ha h3
    (le_trans (le_add_right _ _) hk) (le_trans (le_add_right _ _) hl)
  have dv := values_at_later_stages v q J a b k l hq hb ha h4
    (le_trans (le_add_left _ _) hk) (le_trans (le_add_left _ _) hl)
  have hm : Γ ⊢[PRAAx] bounded (derivative q J l b a) M one :=
    scheduled_derivative_bounded q J l (centeredVertex J b zero a zero) hq (point_small J a b hb ha h4)
  have ratios := quotient_distance (derivative q J k b a) (derivative q J l b a)
    (value q J k a b) (value q J l a b) one two B B M (unit v) hB hB hU
    (report_floor q J r b m hq hb h4 near) (report_floor q J t b m hq hb h4 near) hm du dv
  have payment : Γ ⊢[PRAAx] le (C*unit s) (one*unit v) :=
    le_congr (mul_comm _ _) ((pw_add two s (binaryLength C)).eqSymm.eqTrans (one_mul _).eqSymm)
      (mul_le_mul_left (unit s) (binary_length_correct C).andE₁)
  exact distance_radius_mono _ _ C (unit v) one (unit s) hU (unit_positive s) payment
    (distance_congr (.eqRefl _) (.eqRefl _) (congrAdd (one_mul B) (.eqRefl _)) (.eqRefl _) ratios)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPrincipalRealLogDerivative
