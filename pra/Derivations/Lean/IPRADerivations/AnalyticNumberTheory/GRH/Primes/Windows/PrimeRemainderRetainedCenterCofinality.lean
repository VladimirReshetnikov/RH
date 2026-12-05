import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderChartCenter
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightRawDerivative
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorRightDividedDifference

/-! Compare the first translated coefficients of two late original
retained Taylor tables at physical s = 1 using one common real mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRetainedCenterCofinality

open_ipra
open LeanProofs.IPRA.Analysis
open ChangedLevelGridMesh (centered_vertex_scale subst_centeredVertex)
open CountedDiskPrincipalPoleCollar (polePoint)
open GaussianBalancedRadiusSyntax (coefficient)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianExponentialReference (unit_monotone)
open GaussianFastValueCut (distance_difference_same)
open GaussianRationalDistanceOrder (distance_congr distance_from_model_comparison distance_radius_mono
  distance_symmetric distance_triangle_same)
open GaussianRationalHorner (canonical canonical_pair evaluate qmul)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalTravelScaling (inverse_radius)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (count)
open PrimeRemainderChartCenter (centeredTable linear_at_one pole_point_eq_vertex retainedTable retained_length
  scheduled_degree_positive)
open PrincipalRightRawDerivative (derivative_eq_quotient_at_base)
open PrincipalRightRawDifference (adjacent_increment)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorBudgets (termCountFor)
open RationalNormalForm (normalize_well_formed)
open RetainedReportVertexAgreement (equivalent_inner_radius)
open RetainedTaylorDegreeBudget (innerNumerator magnitude outerNumerator)
open RetainedTaylorEvaluationName (clock later_observation sample scheduled source)
open RetainedTaylorRightDividedDifference (scheduled_derivative_error_at_step)
open RightGridVertexTranslation (centered_vertex_inner_disk)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def derivativeAtOne (s q o J : PTm n) : PTm n :=
  let d := pred (termCountFor q J (clock s))
  coefficient (centeredTable (retainedTable s q o J) d J) d one

theorem derivative_readback (s q o J : PTm n) :
    Γ ⊢[PRAAx] derivativeAtOne s q o J ≐
      GaussianRationalHornerDerivative.evaluate (retainedTable s q o J) (polePoint J) :=
  (linear_at_one _ _ _ (scheduled_degree_positive q J (clock s))).eqTrans
    (derivative_eq_quotient_at_base _ _ _ (retained_length s q o J)).eqSymm

private theorem center_on_mesh (J D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] polePoint J ≐ centeredVertex J D zero D zero := by
  have read : Γ ⊢[PRAAx] centeredVertex J (one*D) zero (one*D) (zero*D) ≐
      centeredVertex J D zero D zero := by
    ipra_congr (centeredVertex (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl J,one_mul D,.eqRefl zero,one_mul D,(by ipra_ring)] using [subst_centeredVertex]
  exact (pole_point_eq_vertex J).eqTrans
    ((centered_vertex_scale J one zero one zero D (le_refl one) hD).eqTrans read)

private theorem real_query_admitted (J D i : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hlo : Γ ⊢[PRAAx] le D i) (hhi : Γ ⊢[PRAAx] le i (num 4*D)) :
    Γ ⊢[PRAAx] canonical (centeredVertex J D zero i zero) ⋏
      bounded (centeredVertex J D zero i zero) (innerNumerator J) (num 128) := by
  have left := le_trans hlo (le_congr (one_mul i) (.eqRefl _)
    (mul_le_mul_right i (Common.one_le_succ (num 31))))
  exact .andI (canonical_pair _ _ (normalize_well_formed _ _ hD) (normalize_well_formed _ _ hD))
    (equivalent_inner_radius J _ (centered_vertex_inner_disk J D zero i zero hD left hhi
      (zero_le _) (zero_le _)))

theorem center_admitted (J : PTm n) :
    Γ ⊢[PRAAx] canonical (polePoint J) ⋏ bounded (polePoint J) (innerNumerator J) (num 128) := by
  have h := real_query_admitted (Γ := Γ) J one one (le_refl one) (le_refl one)
    (le_of_eq_add (d := num 3) (by ipra_ring))
  have e := (pole_point_eq_vertex (Γ := Γ) J).eqSymm
  exact .andI (GaussianRationalHorner.canonical_congr e.eqSymm h.andE₁)
    (GaussianRationalReciprocal.bound_congr e (.eqRefl _) (.eqRefl _) h.andE₂)

def meshError (q J : PTm n) : PTm n :=
  magnitude q J*outerNumerator J*outerNumerator J*outerNumerator J

/-- Finite stability with separate steps for the real mesh and the
value observation clock. The latter pays for the inverse real step. -/
theorem at_later_observations (v q o J k l D : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hD : Γ ⊢[PRAAx] le one D) (hk : Γ ⊢[PRAAx] le v k) (hl : Γ ⊢[PRAAx] le v l) :
    Γ ⊢[PRAAx] distanceBounded (derivativeAtOne k q o J) (derivativeAtOne l q o J)
      (num 4*D*D+(meshError q J+meshError q J)*unit v) (unit v*D) := by
  let z := polePoint J
  let w := centeredVertex J D zero (succ D) zero
  let M := meshError q J
  let Q (s : PTm n) := qmul (radiusPoint D one)
    (qsub (sample s q o J w) (sample s q o J z))
  have hz := center_admitted (Γ := Γ) J
  have hw : Γ ⊢[PRAAx] canonical w ⋏ bounded w (innerNumerator J) (num 128) :=
    real_query_admitted J D (succ D) hD (le_succ_self D)
      (le_trans (le_congr (by ipra_ring) (.eqRefl _) (add_le_add_left D hD))
        (le_of_eq_add (d := two*D) (by ipra_ring)))
  have step : Γ ⊢[PRAAx] qsub w z ≐ radiusPoint one D :=
    (GaussianRationalSyntheticDivision.qsub_congr (.eqRefl _) (center_on_mesh J D hD)).eqTrans
      (adjacent_increment J D zero D zero hD)
  have difference (s : PTm n) : Γ ⊢[PRAAx] distanceBounded (Q s) (derivativeAtOne s q o J) M D :=
    distance_congr (.eqRefl _) (derivative_readback s q o J).eqSymm (.eqRefl _) (.eqRefl _)
      (scheduled_derivative_error_at_step q o J (clock s) z w (radiusPoint one D) (radiusPoint D one) D
        hq ho hD hz hw step (radius_bounded one D hD) (inverse_radius one D (le_refl one) hD))
  have hU := unit_positive (Γ := Γ) v
  have observations (x : PTm n) (hx : Γ ⊢[PRAAx] canonical x ⋏ bounded x (innerNumerator J) (num 128)) :
      Γ ⊢[PRAAx] distanceBounded (sample k q o J x) (sample l q o J x) two (unit v) := by
    have hsrc : Γ ⊢[PRAAx] source q o J x := .andI hq (.andI ho hx)
    have dx := later_observation v (clock k) q o J x hsrc (add_le_add_right _ hk)
    have dy := later_observation v (clock l) q o J x hsrc (add_le_add_right _ hl)
    exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
      (distance_triangle_same _ _ _ _ _ _ hU dx (distance_symmetric _ _ _ _ hU dy))
  have model : Γ ⊢[PRAAx] distanceBounded (Q k) (Q l) (num 4*D) (unit v) :=
    distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
      (distance_mul_left_one hU (radius_bounded D one (le_refl one))
        (distance_difference_same _ _ _ _ _ _ _ hU (observations w hw) (observations z hz)))
  exact distance_from_model_comparison (num 4*D) (unit v) D M M hU hD
    (distance_symmetric _ _ _ _ hD (difference k)) model
    (distance_symmetric _ _ _ _ hD (difference l))

def meshExponent (s q J : PTm n) : PTm n := succ s+binaryLength (meshError q J+meshError q J)

def workingPrecision (s q J : PTm n) : PTm n := meshExponent s q J+s+num 3

/-- The explicit mesh pays the approximation error, and the working
clock pays the same mesh's rescaling of both value comparisons. -/
theorem derivatives_at_precision (s q o J k l : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hk : Γ ⊢[PRAAx] le (workingPrecision s q J) k)
    (hl : Γ ⊢[PRAAx] le (workingPrecision s q J) l) :
    Γ ⊢[PRAAx] distanceBounded (derivativeAtOne k q o J) (derivativeAtOne l q o J) one (unit s) := by
  let M := meshError q J
  let E := meshExponent s q J
  let D := unit E
  let v := workingPrecision s q J
  let U := unit v
  have hD := unit_positive (Γ := Γ) E
  have hU := unit_positive (Γ := Γ) v
  have hmesh : Γ ⊢[PRAAx] le ((M+M)*unit (succ s)) D :=
    le_congr (.eqRefl _) (pw_add two (succ s) (binaryLength (M+M))).eqSymm
      (le_congr (mul_comm _ _) (.eqRefl _)
        (mul_le_mul_left (unit (succ s)) (binary_length_correct (M+M)).andE₁))
  have twice : Γ ⊢[PRAAx] unit (succ s) ≐ unit s*two := pw_succ two s
  have exponent : Γ ⊢[PRAAx] D*unit s*num 8 ≐ U :=
    (congrMul (pw_add two E s).eqSymm (pw_numeral 2 3).eqSymm).eqTrans
      (pw_add two (E+s) (num 3)).eqSymm
  have hwork : Γ ⊢[PRAAx] num 4*D*unit (succ s) ≐ U :=
    (congrMul (.eqRefl _) twice).eqTrans ((by ipra_ring : Γ ⊢[PRAAx]
      num 4*D*(unit s*two) ≐ D*unit s*num 8).eqTrans exponent)
  have first : Γ ⊢[PRAAx] le (num 4*D*D*unit (succ s)) (U*D) :=
    le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right D (le_congr hwork.eqSymm (.eqRefl _) (le_refl U)))
  have last : Γ ⊢[PRAAx] le ((M+M)*U*unit (succ s)) (U*D) :=
    le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left U hmesh)
  have paid : Γ ⊢[PRAAx] le ((num 4*D*D+(M+M)*U)*unit s) (one*(U*D)) := by
    apply Common.mul_cancel_le Common.one_le_two
    have e : Γ ⊢[PRAAx] (two*((num 4*D*D+(M+M)*U)*unit s)) ≐
        num 4*D*D*unit (succ s)+(M+M)*U*unit (succ s) :=
      (by ipra_ring : Γ ⊢[PRAAx] (two*((num 4*D*D+(M+M)*U)*unit s)) ≐
        (num 4*D*D+(M+M)*U)*(unit s*two)).eqTrans
        ((congrMul (.eqRefl _) twice.eqSymm).eqTrans (by ipra_ring))
    exact le_congr e.eqSymm (by ipra_ring) (Common.add_le_add first last)
  exact distance_radius_mono _ _ _ _ one (unit s) (Common.one_le_mul _ _ hU hD) (unit_positive s) paid
    (at_later_observations v q o J k l D hq ho hD hk hl)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRetainedCenterCofinality
