import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderChartCenter
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorStageAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightUniformDerivative
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightRawDerivative

/-! Compare the original regularized principal derivative at a variable
real rational argument using an independently refined mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPrincipalRealDerivative

open_ipra
open LeanProofs.IPRA.Analysis
open ChangedLevelGridMesh (centered_vertex_scale subst_centeredVertex)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianFastValueCut (distance_difference_same)
open GaussianRationalDistanceOrder (distance_congr distance_from_model_comparison distance_radius_mono
  distance_symmetric distance_triangle_same)
open GaussianRationalHorner (canonical canonical_pair evaluate positive_product)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qsub_congr)
open GaussianRationalTranslation (evaluate_congr)
open GeneratedVertexNormSamples (principalValue)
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

theorem real_query (J D i : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] centeredQuery J i D zero zero D ≐ centeredVertex J D zero i zero := by
  have e : Γ ⊢[PRAAx] centeredQuery J i D zero zero D ≐ centeredQuery J i D zero (D*zero) D := by
    ipra_congr (centeredQuery (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
      with [.eqRefl J,.eqRefl i,.eqRefl D,.eqRefl zero,(by ipra_ring),.eqRefl D] using [subst_centeredQuery]
  exact e.eqTrans (query_eq_vertex J D zero i zero hD)

def pairStage (q J v i : PTm n) : PTm n :=
  queryStage q J v i zero zero+queryStage q J v (succ i) zero zero

def meshError (q J : PTm n) : PTm n := derivativeCap q J*outerNumerator J

def derivative (q J k S i : PTm n) : PTm n :=
  GaussianRationalHornerDerivative.evaluate (source q J k) (centeredVertex J S zero i zero)

/-- The exact original principal Taylor derivative at the first real
mesh node, compared through the values at both adjacent nodes. -/
theorem at_later_stages (v q J k l D I : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D)
    (hI : Γ ⊢[PRAAx] le D I) (right : Γ ⊢[PRAAx] le (succ I) (num 4*D))
    (hk : Γ ⊢[PRAAx] le (pairStage q J v I) k) (hl : Γ ⊢[PRAAx] le (pairStage q J v I) l) :
    Γ ⊢[PRAAx] distanceBounded (derivative q J k D I) (derivative q J l D I)
      (num 4*D*D+(meshError q J+meshError q J)*unit v) (unit v*D) := by
  let z := centeredVertex J D zero I zero
  let w := centeredVertex J D zero (succ I) zero
  let M := meshError q J
  let Q (r : PTm n) := adjacentQuotient (evaluate (source q J r) z) (evaluate (source q J r) w) D
  have can (i : PTm n) : Γ ⊢[PRAAx] canonical (centeredVertex J D zero i zero) :=
    canonical_pair _ _ (normalize_well_formed _ _ hD) (normalize_well_formed _ _ hD)
  have doubled (i : PTm n) (h : Γ ⊢[PRAAx] le D i) : Γ ⊢[PRAAx] le D (two*i) :=
    le_trans h (le_congr (one_mul i) (.eqRefl _) (mul_le_mul_right i Common.one_le_two))
  have radius (i : PTm n) (hi : Γ ⊢[PRAAx] le D i) (hr : Γ ⊢[PRAAx] le i (num 4*D)) :
      Γ ⊢[PRAAx] bounded (centeredVertex J D zero i zero) (innerNumerator J) (num 8) :=
    centered_vertex_three_eighths_gap J D zero i zero hD (doubled i hi) hr (zero_le _) (zero_le _)
  have hR := le_trans (le_succ_self I) right
  have hRd := le_trans hI (le_succ_self I)
  have difference (r : PTm n) : Γ ⊢[PRAAx] distanceBounded (Q r) (derivative q J r D I) M D :=
    scheduled_adjacent_derivative_error q J r z w D hq hD (radius I hI hR) (radius _ hRd right)
      (can I) (can (succ I)) (adjacent_increment J D zero I zero hD)
  have hU := unit_positive (Γ := Γ) v
  have observed (i : PTm n) (hi : Γ ⊢[PRAAx] le D i) (hr : Γ ⊢[PRAAx] le i (num 4*D))
      (hs : Γ ⊢[PRAAx] le (queryStage q J v i zero zero) (pairStage q J v I)) :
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
  have atZ := observed I hI hR (le_add_right _ _)
  have atW := observed (succ I) hRd right (le_add_left _ _)
  have model : Γ ⊢[PRAAx] distanceBounded (Q k) (Q l) (num 4*D) (unit v) :=
    distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
      (distance_mul_left_one hU (radius_bounded D one (le_refl one))
        (distance_difference_same _ _ _ _ _ _ _ hU atW atZ))
  exact distance_from_model_comparison (num 4*D) (unit v) D M M hU hD
    (distance_symmetric _ _ _ _ hD (difference k)) model
    (distance_symmetric _ _ _ _ hD (difference l))

def meshFactor (r q J : PTm n) : PTm n :=
  unit (succ r+binaryLength (meshError q J+meshError q J))

def valuePrecision (r q J b : PTm n) : PTm n :=
  binaryLength (num 8*(b*meshFactor r q J)*unit r)

/-- Two exact finite differences after refining the original real mesh. -/
def derivativeStage (r q J a b : PTm n) : PTm n :=
  pairStage q J (valuePrecision r q J b) (a*meshFactor r q J)

/-- At any numerical real point (1 \leq a/b \leq 3), two arbitrary
later principal Taylor stages have the same derivative up to the
requested dyadic unit. -/
theorem derivatives_at_precision (r q J a b k l : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] le b a) (h3 : Γ ⊢[PRAAx] le a (num 3*b))
    (hk : Γ ⊢[PRAAx] le (derivativeStage r q J a b) k)
    (hl : Γ ⊢[PRAAx] le (derivativeStage r q J a b) l) :
    Γ ⊢[PRAAx] distanceBounded (derivative q J k b a) (derivative q J l b a) one (unit r) := by
  let M := meshError q J
  let F := meshFactor r q J
  let T := b*F
  let i := a*F
  let p := valuePrecision r q J b
  let U := unit p
  let z := centeredVertex J b zero a zero
  let y := centeredVertex J T zero i zero
  have hF : Γ ⊢[PRAAx] le one F := unit_positive _
  have hT : Γ ⊢[PRAAx] le one T := positive_product _ _ hb hF
  have ih : Γ ⊢[PRAAx] le T i := mul_le_mul_right F ha
  have top : Γ ⊢[PRAAx] le i (num 3*T) :=
    le_congr (.eqRefl _) (by dsimp only [T]; ipra_ring) (mul_le_mul_right F h3)
  have right : Γ ⊢[PRAAx] le (succ i) (num 4*T) :=
    le_congr (succ_eq_add_one i).eqSymm (by ipra_ring) (add_le_add₂ top hT)
  have mesh := at_later_stages p q J k l T i hq hT ih right hk hl
  have zEq : Γ ⊢[PRAAx] z ≐ y := by
    refine (centered_vertex_scale J b zero a zero F hb hF).eqTrans ?_
    ipra_congr (centeredVertex (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl J,.eqRefl T,.eqRefl zero,.eqRefl i,(zero_mul F)] using [subst_centeredVertex]
  have derEq (j : PTm n) : Γ ⊢[PRAAx] derivative q J j b a ≐ derivative q J j T i := by
    unfold derivative
    ipra_congr (GaussianRationalHornerDerivative.evaluate (var 0) (var 1) : PTm 2) with [.eqRefl _,zEq]
  have hmesh : Γ ⊢[PRAAx] le ((M+M)*unit (succ r)) F :=
    le_congr (mul_comm _ _) (pw_add two (succ r) (binaryLength (M+M))).eqSymm
      (mul_le_mul_left (unit (succ r)) (binary_length_correct (M+M)).andE₁)
  have FT : Γ ⊢[PRAAx] le F T := le_congr (one_mul F) (.eqRefl _) (mul_le_mul_right F hb)
  have twice : Γ ⊢[PRAAx] unit (succ r) ≐ unit r*two := pw_succ two r
  have hwork : Γ ⊢[PRAAx] le (num 4*T*unit (succ r)) U :=
    le_congr (((congrMul (.eqRefl (num 4*T)) twice).eqTrans (by ipra_ring)).eqSymm) (.eqRefl _)
      (binary_length_correct (num 8*T*unit r)).andE₁
  have first : Γ ⊢[PRAAx] le (num 4*T*T*unit (succ r)) (U*T) :=
    le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right T hwork)
  have last : Γ ⊢[PRAAx] le ((M+M)*U*unit (succ r)) (U*T) :=
    le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left U (le_trans hmesh FT))
  have paid : Γ ⊢[PRAAx] le ((num 4*T*T+(M+M)*U)*unit r) (U*T) := by
    apply Common.mul_cancel_le Common.one_le_two
    have e : Γ ⊢[PRAAx] (two*((num 4*T*T+(M+M)*U)*unit r)) ≐
        num 4*T*T*unit (succ r)+(M+M)*U*unit (succ r) :=
      (by ipra_ring : Γ ⊢[PRAAx] (two*((num 4*T*T+(M+M)*U)*unit r)) ≐
        (num 4*T*T+(M+M)*U)*(unit r*two)).eqTrans
        ((congrMul (.eqRefl _) twice.eqSymm).eqTrans (by ipra_ring))
    exact le_congr e.eqSymm (by ipra_ring) (Common.add_le_add first last)
  exact distance_congr (derEq k).eqSymm (derEq l).eqSymm (.eqRefl _) (.eqRefl _)
    (distance_radius_mono _ _ _ _ one (unit r) (positive_product _ _ (unit_positive p) hT) (unit_positive r)
      (le_congr (.eqRefl _) (one_mul _).eqSymm paid) mesh)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPrincipalRealDerivative
