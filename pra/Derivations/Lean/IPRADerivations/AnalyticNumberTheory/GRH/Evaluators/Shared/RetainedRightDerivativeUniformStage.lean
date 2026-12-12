import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Right.RetainedRightRealForwardStep
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedRightTaylorDerivativeCofinality

/-! A fixed real step gives stage stability independently of the contour mesh denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightDerivativeUniformStage

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianFastValueCut (distance_difference_same)
open GaussianRationalDistanceOrder (distance_congr distance_from_model_comparison
  distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalTravelScaling (inverse inverse_radius radius)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)
open GeneratedExponentTables (count)
open QuadraticRightBoxGrid (centeredVertex)
open RetainedRightOrdinateDifference (right_vertex_admitted)
open RetainedRightRealForwardStep (real_forward_step)
open RetainedRightScheduledEulerCofinality (reserve)
open RetainedRightStridedSchedule (stage)
open RetainedRightTaylorDerivativeCofinality (derivativeClock)
open RetainedRightTaylorDerivativeStability (derivative)
open RetainedTaylorDegreeBudget (magnitude outerNumerator)
open RetainedTaylorEvaluationName (clock later_observation scheduled source)
open RetainedTaylorRightDividedDifference (scheduled_derivative_error_at_step)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def derivativeBound (q J : PTm n) : PTm n :=
  let R := outerNumerator J
  magnitude q J*R*R*R

def stepPrecision (r q J : PTm n) : PTm n :=
  succ r+binaryLength (derivativeBound q J+derivativeBound q J)

private def valuePrecision (r q J : PTm n) : PTm n := stepPrecision r q J+succ r+num 2

/-- A mesh-independent lower bound for either original Taylor stage. -/
def uniformStage (r q J : PTm n) : PTm n := clock (valuePrecision r q J)

ipra_subst derivativeBound [RetainedTaylorDegreeBudget.subst_magnitude,RetainedTaylorDegreeBudget.subst_outerNumerator]
ipra_subst stepPrecision [GaussianRootSchedule.subst_binaryLength,PTm.subst_succ]
ipra_subst valuePrecision [PTm.subst_succ,PTm.subst_num]
ipra_subst uniformStage [RetainedTaylorEvaluationName.subst_clock]

theorem value_clock_le_uniform_stage (r q J : PTm n) :
    Γ ⊢[PRAAx] le (clock r) (uniformStage r q J) := by
  ipra_le! using [clock, uniformStage, valuePrecision]

/-- The original canonical derivative observation already pays the new stage floor. -/
theorem uniform_stage_le_derivative_clock (s q J S H : PTm n) :
    Γ ⊢[PRAAx] le (uniformStage s q J) (derivativeClock s q J S H) := by
  let L := reserve s q J S H
  let M := derivativeBound q J
  have sum : Γ ⊢[PRAAx] le (M+M) (unit (succ (binaryLength M))) :=
    le_congr (.eqRefl _) (pw_succ two _).eqSymm
      (by ipra_le! with [(binary_length_correct (Γ := Γ) M).andE₁] using [unit])
  have size : Γ ⊢[PRAAx] le (binaryLength (M+M)) (succ (binaryLength M)) :=
    .orE (lt_or_le _ _) (.botE _ (.impE (binary_length_minimal (M+M) _ Prf.hyp0) sum.wk)) Prf.hyp0
  ipra_le! with [size] using [uniformStage, derivativeClock, clock, stage, valuePrecision,
    stepPrecision, L, M, reserve, derivativeBound]

theorem scheduled_derivatives_at_real_step (r q o J k l z w : PTm n)
    (hz : Γ ⊢[PRAAx] source q o J z) (hw : Γ ⊢[PRAAx] source q o J w)
    (hstep : Γ ⊢[PRAAx] qsub w z ≐ radius one (unit (stepPrecision r q J)))
    (hk : Γ ⊢[PRAAx] le (uniformStage r q J) k) (hl : Γ ⊢[PRAAx] le (uniformStage r q J) l) :
    Γ ⊢[PRAAx] distanceBounded (derivative q o J k z) (derivative q o J l z) one (unit r) := by
  let M := derivativeBound q J
  let v := valuePrecision r q J
  let a := stepPrecision r q J
  let D := unit a
  let t := radius one D
  let u := inverse one D
  have hD : Γ ⊢[PRAAx] le one D := by ipra_pos
  have hv : Γ ⊢[PRAAx] le one (unit v) := by ipra_pos
  have obs (x : PTm n) (hx : Γ ⊢[PRAAx] source q o J x) : Γ ⊢[PRAAx]
      distanceBounded (scheduled q o J k x) (scheduled q o J l x) two (unit v) := by
    have left := later_observation v k q o J x hx hk
    have right := distance_symmetric _ _ _ _ hv (later_observation v l q o J x hx hl)
    exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
      (distance_triangle_same _ _ _ _ _ _ hv left right)
  let Q (s : PTm n) := qmul u (qsub (scheduled q o J s w) (scheduled q o J s z))
  have model : Γ ⊢[PRAAx] distanceBounded (Q k) (Q l) (num 4*D) (unit v) :=
    distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
      (distance_mul_left_one hv (radius_bounded D one (le_refl one))
        (distance_difference_same _ _ _ _ _ _ _ hv (obs w hw) (obs z hz)))
  have near (s : PTm n) : Γ ⊢[PRAAx] distanceBounded (derivative q o J s z) (Q s) M D :=
    distance_symmetric _ _ _ _ hD
      (scheduled_derivative_error_at_step q o J s z w t u D hz.andE₁ hz.andE₂.andE₁ hD
        hz.andE₂.andE₂ hw.andE₂.andE₂ hstep (radius_bounded one D hD) (inverse_radius one D (le_refl one) hD))
  have total := distance_from_model_comparison (num 4*D) (unit v) D M M hv hD (near k) model (near l)
  have errorPaid : Γ ⊢[PRAAx] le ((M+M)*unit (succ r)) D :=
    le_congr (.eqRefl _) ((mul_comm _ _).eqTrans (pw_add two (succ r) (binaryLength (M+M))).eqSymm)
      (mul_le_mul_right (unit (succ r)) (binary_length_correct (Γ := Γ) (M+M)).andE₁)
  have modelEq : Γ ⊢[PRAAx] unit v ≐ num 4*D*unit (succ r) :=
    ((pw_add two (a+succ r) (num 2)).eqTrans
      (congrMul (pw_add two a (succ r)) (pw_numeral 2 2))).eqTrans (by dsimp only [D,unit]; ipra_ring)
  let A := num 4*D*D+(M+M)*unit v
  have hr : Γ ⊢[PRAAx] unit (succ r) ≐ unit r*two := pw_succ two r
  have paid : Γ ⊢[PRAAx] le (A*unit r) (unit v*D) := Common.mul_cancel_le Common.one_le_two
    (by ipra_le! with [congrMul (.eqRefl D) modelEq, mul_le_mul_left (unit v) errorPaid,
      congrMul (.eqRefl A) hr] using [A, D])
  exact distance_radius_mono _ _ A (unit v*D) one (unit r) (by ipra_pos [hv, hD]) (by ipra_pos)
    (by ipra_le! with [paid]) total

/-- At every original right vertex, either derivative can be sampled
at a stage given solely by the requested error and coefficient budget. -/
theorem scheduled_derivatives_at_uniform_stage (r q o J k l S H j : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hk : Γ ⊢[PRAAx] le (uniformStage r q J) k) (hl : Γ ⊢[PRAAx] le (uniformStage r q J) l) :
    let z := centeredVertex J S H (two*S) j
    Γ ⊢[PRAAx] distanceBounded (derivative q o J k z) (derivative q o J l z) one (unit r) := by
  intro z
  let D := unit (stepPrecision r q J)
  let T := S*D
  let w := centeredVertex J T H (two*T+S) (j*D)
  have step := real_forward_step J S H j D hS (by ipra_pos) hj hH
  exact scheduled_derivatives_at_real_step r q o J k l z w
    (.andI hq (.andI ho (right_vertex_admitted J S H j hS hj hH)))
    (.andI hq (.andI ho step.andE₁)) step.andE₂ hk hl

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightDerivativeUniformStage
