import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderChartCenter
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorStageAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightUniformDerivative
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightRawDerivative

/-! Compare the regularized principal Taylor coefficients at physical
s = 1 using the original values at 1 and 1 + 1/D. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPrincipalCenterCofinality

open_ipra
open LeanProofs.IPRA.Analysis
open ChangedLevelGridMesh (centered_vertex_scale subst_centeredVertex)
open CountedDiskPrincipalPoleCollar (polePoint)
open GaussianBalancedRadiusSyntax (coefficient)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianFastValueCut (distance_difference_same)
open GaussianRationalDistanceOrder (distance_congr distance_from_model_comparison distance_radius_mono
  distance_symmetric distance_triangle_same)
open GaussianRationalHorner (canonical canonical_pair evaluate)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qsub_congr)
open GaussianRationalTranslation (evaluate_congr)
open GeneratedVertexNormSamples (principalValue)
open PrimeRemainderChartCenter (centeredTable linear_at_one pole_point_eq_vertex scheduled_degree_positive)
open PrincipalRightRawDerivative (derivative_eq_quotient_at_base)
open PrincipalRightRawDifference (adjacent_increment adjacentQuotient)
open PrincipalRightUniformDerivative (derivativeCap innerNumerator outerNumerator scheduled_adjacent_derivative_error)
open PrincipalTaylorActiveRadius (centered_vertex_three_eighths_gap)
open PrincipalTaylorScheduledTable (scheduled_table_at)
open PrincipalTaylorSplit (source source_length)
open PrincipalTaylorStageAgreement (later_at_query queryStage)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorBudgets (termCountFor)
open RationalNormalForm (normalize_well_formed)
open RetainedLocalEvaluatorAgreement (centeredQuery subst_centeredQuery)
open RetainedReportVertexAgreement (equivalent_inner_radius)
open RetainedWideVertexAgreement (query_eq_vertex)
open RightGridVertexTranslation (centered_vertex_inner_disk)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def derivativeAtOne (q J k : PTm n) : PTm n :=
  let d := pred (termCountFor q J k)
  coefficient (centeredTable (source q J k) d J) d one

theorem derivative_readback (q J k : PTm n) :
    Γ ⊢[PRAAx] derivativeAtOne q J k ≐
      GaussianRationalHornerDerivative.evaluate (source q J k) (polePoint J) :=
  (linear_at_one _ _ _ (scheduled_degree_positive q J k)).eqTrans
    (derivative_eq_quotient_at_base _ _ _ (source_length q J k)).eqSymm

private theorem center_on_mesh (J D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] polePoint J ≐ centeredVertex J D zero D zero := by
  have read : Γ ⊢[PRAAx] centeredVertex J (one*D) zero (one*D) (zero*D) ≐
      centeredVertex J D zero D zero := by
    ipra_congr (centeredVertex (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl J,one_mul D,.eqRefl zero,one_mul D,(by ipra_ring)] using [subst_centeredVertex]
  exact (pole_point_eq_vertex J).eqTrans
    ((centered_vertex_scale J one zero one zero D (le_refl one) hD).eqTrans read)

private theorem real_query (J D i : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] centeredQuery J i D zero zero D ≐ centeredVertex J D zero i zero := by
  have e : Γ ⊢[PRAAx] centeredQuery J i D zero zero D ≐ centeredQuery J i D zero (D*zero) D := by
    ipra_congr (centeredQuery (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
      with [.eqRefl J,.eqRefl i,.eqRefl D,.eqRefl zero,(by ipra_ring),.eqRefl D] using [subst_centeredQuery]
  exact e.eqTrans (query_eq_vertex J D zero i zero hD)

def pairStage (q J v D : PTm n) : PTm n := queryStage q J v D zero zero+queryStage q J v (succ D) zero zero

def meshError (q J : PTm n) : PTm n := derivativeCap q J*outerNumerator J

/-- Both principal stages use the same actual two rational points.
The comparison pays explicitly for the mesh and the cofinal value clock. -/
theorem at_later_stages (v q J k l D : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D)
    (hk : Γ ⊢[PRAAx] le (pairStage q J v D) k) (hl : Γ ⊢[PRAAx] le (pairStage q J v D) l) :
    Γ ⊢[PRAAx] distanceBounded (derivativeAtOne q J k) (derivativeAtOne q J l)
      (num 4*D*D+(meshError q J+meshError q J)*unit v) (unit v*D) := by
  let z := centeredVertex J D zero D zero
  let w := centeredVertex J D zero (succ D) zero
  let M := meshError q J
  let Q (r : PTm n) := adjacentQuotient (evaluate (source q J r) z) (evaluate (source q J r) w) D
  have can (i : PTm n) : Γ ⊢[PRAAx] canonical (centeredVertex J D zero i zero) :=
    canonical_pair _ _ (normalize_well_formed _ _ hD) (normalize_well_formed _ _ hD)
  have doubled (i : PTm n) (h : Γ ⊢[PRAAx] le D i) : Γ ⊢[PRAAx] le D (two*i) :=
    le_trans h (le_congr (one_mul i) (.eqRefl _) (mul_le_mul_right i Common.one_le_two))
  have right : Γ ⊢[PRAAx] le (succ D) (num 4*D) :=
    le_trans (le_congr (by ipra_ring) (.eqRefl _) (add_le_add_left D hD))
      (le_of_eq_add (d := two*D) (by ipra_ring))
  have radius (i : PTm n) (hi : Γ ⊢[PRAAx] le D i) (hr : Γ ⊢[PRAAx] le i (num 4*D)) :
      Γ ⊢[PRAAx] bounded (centeredVertex J D zero i zero) (innerNumerator J) (num 8) :=
    centered_vertex_three_eighths_gap J D zero i zero hD (doubled i hi) hr (zero_le _) (zero_le _)
  have eqz := center_on_mesh (Γ := Γ) J D hD
  have difference (r : PTm n) : Γ ⊢[PRAAx] distanceBounded (Q r) (derivativeAtOne q J r) M D := by
    have eq : Γ ⊢[PRAAx] derivativeAtOne q J r ≐ GaussianRationalHornerDerivative.evaluate (source q J r) z := by
      refine (derivative_readback q J r).eqTrans ?_
      ipra_congr (GaussianRationalHornerDerivative.evaluate (var 0) (var 1) : PTm 2) with [.eqRefl _,eqz]
    exact distance_congr (.eqRefl _) eq.eqSymm (.eqRefl _) (.eqRefl _)
      (scheduled_adjacent_derivative_error q J r z w D hq hD
        (radius D (le_refl _) (le_trans (le_succ_self _) right)) (radius _ (le_succ_self _) right)
        (can D) (can (succ D)) (adjacent_increment J D zero D zero hD))
  have hU := unit_positive (Γ := Γ) v
  have observed (i : PTm n) (hi : Γ ⊢[PRAAx] le D i) (hr : Γ ⊢[PRAAx] le i (num 4*D))
      (hs : Γ ⊢[PRAAx] le (queryStage q J v i zero zero) (pairStage q J v D)) :
      let x := centeredVertex J D zero i zero
      Γ ⊢[PRAAx] distanceBounded (evaluate (source q J k) x) (evaluate (source q J l) x) two (unit v) := by
    intro x
    let a := centeredQuery J i D zero zero D
    have ea := real_query (Γ := Γ) J D i hD
    have left := le_trans hi (le_congr (one_mul i) (.eqRefl _)
      (mul_le_mul_right i (Common.one_le_succ (num 31))))
    have ha : Γ ⊢[PRAAx] bounded a (RetainedTaylorDegreeBudget.innerNumerator J) (num 128) :=
      bound_congr ea.eqSymm (.eqRefl _) (.eqRefl _) (equivalent_inner_radius J _
        (centered_vertex_inner_disk J D zero i zero hD left hr (zero_le _) (zero_le _)))
    have ev (r : PTm n) : Γ ⊢[PRAAx] principalValue q J r a ≐ evaluate (source q J r) x :=
      evaluate_congr (scheduled_table_at q J r) ea
    have xk := later_at_query q J v i D zero zero D k hq hD hD left ha (le_trans hs hk)
    have xl := later_at_query q J v i D zero zero D l hq hD hD left ha (le_trans hs hl)
    exact distance_congr (ev k) (ev l) (by ipra_ring) (.eqRefl _)
      (distance_triangle_same _ _ _ _ _ _ hU xk (distance_symmetric _ _ _ _ hU xl))
  have atZ := observed D (le_refl _) (le_trans (le_succ_self _) right) (le_add_right _ _)
  have atW := observed (succ D) (le_succ_self _) right (le_add_left _ _)
  have model : Γ ⊢[PRAAx] distanceBounded (Q k) (Q l) (num 4*D) (unit v) :=
    distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
      (distance_mul_left_one hU (radius_bounded D one (le_refl one))
        (distance_difference_same _ _ _ _ _ _ _ hU atW atZ))
  exact distance_from_model_comparison (num 4*D) (unit v) D M M hU hD
    (distance_symmetric _ _ _ _ hD (difference k)) model
    (distance_symmetric _ _ _ _ hD (difference l))

theorem derivatives_at_precision (s v q J k l D : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D)
    (hk : Γ ⊢[PRAAx] le (pairStage q J v D) k) (hl : Γ ⊢[PRAAx] le (pairStage q J v D) l)
    (hpay : Γ ⊢[PRAAx] le ((num 4*D*D+(meshError q J+meshError q J)*unit v)*unit s) (unit v*D)) :
    Γ ⊢[PRAAx] distanceBounded (derivativeAtOne q J k) (derivativeAtOne q J l) one (unit s) :=
  distance_radius_mono _ _ _ _ one (unit s) (Common.one_le_mul _ _ (unit_positive v) hD) (unit_positive s)
    (le_congr (.eqRefl _) (one_mul _).eqSymm hpay) (at_later_stages v q J k l D hq hD hk hl)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPrincipalCenterCofinality
