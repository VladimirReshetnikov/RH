import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinStage
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorUniformDerivativeBound
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorRightStripMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedRightDerivativeUniformStage

/-! The contour's negative logarithmic derivative is stable at a
stage controlled by the accuracy and the chart alone. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinStageStability

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianNamedDifference (negative_distance)
open GaussianRationalDistanceOrder
  (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalLowerBounds (lower_congr)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalQuotientPerturbation (quotient_distance)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (count)
open GeneratedVertexNormSamples (values_succ)
open PrimeRemainderRetainedRealChart (forward_chart_guard forward_right_guard)
open PrimeWindowTowerCharactersSum (logDerivative)
open QuadraticRightBoxGrid (centeredVertex)
open RetainedRightDerivativeUniformStage
  (scheduled_derivatives_at_real_step stepPrecision uniformStage value_clock_le_uniform_stage)
open RetainedRightTaylorDerivativeStability (derivative)
open RetainedTaylorEvaluationName (clock later_observation scheduled scheduled_at)
open RetainedTaylorUniformDerivativeBound (derivativeCap scheduled_derivative_bounded)
open RHContourMellinStage (name_against_table)
open StageOneOverlapChart (chart_admitted forward_increment ordinate_scaled)
open StageOneOverlapClassSum (log_derivative_read)
open StageOneOverlapLogDerivative (progressionPrecision taylorStage)
open WideRightNames (charName)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def budget (q J : PTm n) := num 4+num 32*derivativeCap q J
def bits (r q J : PTm n) := num 8+r+binaryLength (budget q J)
def stage (r q J : PTm n) := uniformStage (bits r q J) q J

/-- Denominator and derivative values transport at the same fixed
clock even when the rational report point has a large denominator. -/
theorem stable (r q o J k l a b H j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q)) (hb : Γ ⊢[PRAAx] le one b)
    (left : Γ ⊢[PRAAx] le (two*b) a) (right : Γ ⊢[PRAAx] le a (num 3*b))
    (hj : Γ ⊢[PRAAx] le j (two*(b*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hk : Γ ⊢[PRAAx] le (stage r q J) k) (hl : Γ ⊢[PRAAx] le (stage r q J) l) :
    let z := centeredVertex J b H a j
    Γ ⊢[PRAAx] distanceBounded (logDerivative q o J k z) (logDerivative q o J l z) one (unit r) := by
  intro z
  let v := bits r q J
  let D := unit (stepPrecision v q J)
  let T := b*D
  let A := a*D+b
  let w := centeredVertex J T H A (j*D)
  let M := derivativeCap q J
  have hD := unit_positive (Γ := Γ) (stepPrecision v q J)
  have hV := unit_positive (Γ := Γ) v
  have hbA : Γ ⊢[PRAAx] le b a :=
    le_trans (le_congr (one_mul b) (.eqRefl _) (mul_le_mul_right b Common.one_le_two)) left
  have room : Γ ⊢[PRAAx] le a (num 4*b) :=
    le_trans right (mul_le_mul_right b (by ipra_le!))
  have src := chart_admitted q o J a b H j hq ho hb hbA room hj hH
  have stepSrc := chart_admitted q o J A T H (j*D) hq ho (Common.one_le_mul _ _ hb hD)
    (le_of_lt (forward_right_guard a b D hb hbA)) (forward_chart_guard a b D right hD)
    (ordinate_scaled b H j D hj) hH
  have deriv := scheduled_derivatives_at_real_step v q o J k l z w src stepSrc
    (forward_increment J a b H j D hb hD) hk hl
  have valueClock := value_clock_le_uniform_stage (Γ := Γ) v q J
  have kPaid := le_trans valueClock hk
  have lPaid := le_trans valueClock hl
  have values := distance_triangle_same _ _ _ _ _ _ hV (later_observation v k q o J z src kPaid)
    (distance_symmetric _ _ _ _ hV (later_observation v l q o J z src lPaid))
  have early : Γ ⊢[PRAAx] le (num 8) v := le_trans (le_add_right _ _) (le_add_right _ _)
  have read (s : PTm n) := (values_succ (Γ := Γ) q J s z o ho).eqTrans (scheduled_at q o J s z).eqSymm
  have lower (s : PTm n) (pay : Γ ⊢[PRAAx] le (clock v) s) :=
    lower_congr (read s) (.eqRefl _) (.eqRefl _)
      (RetainedTaylorRightStripMargin.stored_lower v q o J s b H a j hq ho hb left room hj hH early pay)
  have cap := scheduled_derivative_bounded q o J l z src.andE₁ ho src.andE₂.andE₂.andE₂
  have quot := quotient_distance (derivative q o J k z) (derivative q o J l z)
    (scheduled q o J k z) (scheduled q o J l z) one (one+one) (num 4) (num 4) M (unit v)
    (by ipra_le!) (by ipra_le!) hV (lower k kPaid) (lower l lPaid) cap deriv values
  have near : Γ ⊢[PRAAx] distanceBounded (logDerivative q o J k z) (logDerivative q o J l z)
      (budget q J) (unit v) := distance_congr (log_derivative_read q o J k a b H j).eqSymm
    (log_derivative_read q o J l a b H j).eqSymm (by dsimp only [M,budget]; ipra_ring) (.eqRefl _)
    (negative_distance _ _ _ _ hV quot)
  let uLen := binaryLength (budget q J)
  have order : Γ ⊢[PRAAx] le (uLen+r) v := by
    dsimp only [uLen,v,bits]
    ipra_le!
  have expand : Γ ⊢[PRAAx] unit (uLen+r) ≐ unit uLen*unit r := pw_add two uLen r
  have paid : Γ ⊢[PRAAx] le (budget q J*unit r) (unit v) :=
    le_trans (mul_le_mul_right _ (binary_length_correct (budget q J)).andE₁)
      (le_congr expand (.eqRefl _) (unit_monotone order))
  exact distance_radius_mono _ _ _ _ one (unit r) hV (unit_positive _)
    (le_congr (.eqRefl _) (one_mul _).eqSymm paid) near

theorem name_against_stable_table (r q o J k s a b H j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q)) (hb : Γ ⊢[PRAAx] le one b)
    (left : Γ ⊢[PRAAx] le (two*b) a) (right : Γ ⊢[PRAAx] le a (num 3*b))
    (hj : Γ ⊢[PRAAx] le j (two*(b*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hk : Γ ⊢[PRAAx] le (stage (succ r) q J) k)
    (later : Γ ⊢[PRAAx] le (progressionPrecision (succ r) b) s) :
    Γ ⊢[PRAAx] distanceBounded (charName q o s a b j (b*H))
      (logDerivative q o J k (centeredVertex J b H a j)) one (unit r) := by
  let p := succ r
  let l := taylorStage p q J b+stage p q J
  have ha : Γ ⊢[PRAAx] lt b a := by ipra_le sl left + sl hb
  have hU := unit_positive (Γ := Γ) p
  have name := name_against_table p q o J l s a b H j hq ho hb ha right hj hH (le_add_right _ _) later
  have tables := stable p q o J l k a b H j hq ho hb left right hj hH (le_add_left _ _) hk
  have growth : Γ ⊢[PRAAx] unit p ≐ unit r*two := pw_succ two r
  have pay : Γ ⊢[PRAAx] le ((one+one)*unit r) (one*unit p) :=
    le_congr (by ipra_ring : Γ ⊢[PRAAx] unit r*two ≐ (one+one)*unit r)
      (growth.eqSymm.eqTrans (one_mul _).eqSymm) (le_refl _)
  exact distance_radius_mono _ _ _ _ one (unit r) hU (unit_positive r) pay
    (distance_triangle_same _ _ _ _ _ _ hU name tables)

#print axioms stable
#print axioms name_against_stable_table

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinStageStability
