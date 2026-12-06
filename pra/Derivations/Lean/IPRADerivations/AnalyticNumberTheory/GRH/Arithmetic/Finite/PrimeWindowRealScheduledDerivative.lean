import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrimeWindowRealFixedMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorRightDividedDifference

/-! A fixed-conductor bound on the actual scheduled high-level Horner
derivative, obtained by a refined step on the original mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowRealScheduledDerivative

open_ipra
open LeanProofs.IPRA.Analysis
open ChangedLevelGridMesh (centered_vertex_scale subst_centeredVertex)
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric norm_from_distance_same)
open GaussianRationalHorner (ofGaussian_canonical ofGaussian_represents positive_product qmul)
open GaussianRationalMetric (bounded bounded_of_same_denominator distanceBounded qsub)
open GaussianRationalReciprocal (bounded_product)
open GaussianFastValueCut (distance_difference_same)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qadd_sub_cancel qsub_congr)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (count)
open GeneratedRealCharacterDigits (squarePrincipal)
open PrimeWindowRealFixedMesh (fixed_variation)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorBudgets (coefficientPrecisionFor)
open RetainedCenterVertexCollar (vertex_source)
open RetainedRightOrdinateDifference
  (centered_vertex_succ inverseOrdinateStep inverse_ordinate_step_bound ordinate_step_inverse ordinateStep)
open RetainedTaylorDegreeBudget (magnitude outerNumerator)
open RetainedTaylorEvaluationName (clock data later_observation nameF sample_at scheduled source)
open RetainedTaylorHornerRefinement (tableAt)
open RetainedTaylorRightDividedDifference (scheduled_derivative_error_at_step)
open RetainedTaylorValueLipschitz (cap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev four : PTm n := two*two

private def curvature (q J : PTm n) :=
  let R := outerNumerator J
  magnitude q J*R*R*R

private def mesh (q J S : PTm n) := S*succ (curvature q J)

/-- The precision at which the fine-step and roundoff budgets meet. -/
def derivativePrecision (q J S : PTm n) := binaryLength (two*mesh q J S)

/-- A bound on the original derivative depending only on the fixed
conductor, independent of both the high exponent and chart. -/
def derivativeCap (M : PTm n) := one+(two+(one+cap (M*M) zero+one))

private theorem step_bound (T : PTm n) (hT : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] bounded (ordinateStep T) one T := by
  have norm : Γ ⊢[PRAAx] ComplexLogarithmRemainder.normSq (ComplexPhase.numerator one zero : PTm n) ≐ one := by
    apply deriveNat
    rw [ComplexPhase.numerator,ComplexLogarithmRemainder.normSq_code (Γ := Γ)]
    simp [ZT.toZ,ZT.ofNat]
  exact bounded_of_same_denominator hT (ofGaussian_represents _ _ hT)
    (le_congr norm.eqSymm (by ipra_ring) (le_refl one))

private theorem step_readback (J T H a b : PTm n) (hT : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] qsub (centeredVertex J T H a (succ b)) (centeredVertex J T H a b) ≐ ordinateStep T :=
  (qsub_congr (centered_vertex_succ J T H a b hT).eqSymm (.eqRefl _)).eqTrans
    (qadd_sub_cancel _ _ (ofGaussian_canonical _ _ hT))

/-- All sufficiently late original scheduled derivatives obey the
fixed-conductor bound at every admitted near-one mesh query. -/
theorem scheduled_bound (M k o J f S H i r : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd four M) (hk : Γ ⊢[PRAAx] le two k)
    (ho : Γ ⊢[PRAAx] lt o (count (pw M k))) (h : Γ ⊢[PRAAx] squarePrincipal (pw M k) o)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (num 8))
    (hi₁ : Γ ⊢[PRAAx] le S (num 32*i)) (hi₂ : Γ ⊢[PRAAx] le i (num 4*S)) (hr : Γ ⊢[PRAAx] lt r (two*(S*H)))
    (hStage : Γ ⊢[PRAAx] le (clock (derivativePrecision (pw M k) J S)) f) :
    let P := pw M k
    let C := tableAt P o J f (coefficientPrecisionFor P J f)
    Γ ⊢[PRAAx] bounded (GaussianRationalHornerDerivative.evaluate C (centeredVertex J S H i r))
      (derivativeCap M) one := by
  let P := pw M k
  let Q := M*M
  let R := outerNumerator J
  let B := curvature P J
  let C := tableAt P o J f (coefficientPrecisionFor P J f)
  let m := succ B
  let T := mesh P J S
  let a := i*m
  let b := r*m
  let s := derivativePrecision P J S
  let Z := centeredVertex J S H i r
  let z := centeredVertex J T H a b
  let w := centeredVertex J T H a (succ b)
  let z₀ := centeredVertex zero T H a b
  let w₀ := centeredVertex zero T H a (succ b)
  let F := one+cap Q zero+one
  let U := qmul (inverseOrdinateStep T) (qsub (ap2 nameF s (data P o J w)) (ap2 nameF s (data P o J z)))
  let V := qmul (inverseOrdinateStep T) (qsub (scheduled P o J f w) (scheduled P o J f z))
  let Y := GaussianRationalHornerDerivative.evaluate C Z
  have hP := pw_one_le (le_of_lt hM) k
  have hm : Γ ⊢[PRAAx] le one m := Common.one_le_succ B
  have hT := positive_product S m hS hm
  have l₁ : Γ ⊢[PRAAx] le T (num 32*a) :=
    le_congr (.eqRefl _) (by dsimp only [a]; ipra_ring) (mul_le_mul_right m hi₁)
  have l₂ : Γ ⊢[PRAAx] le a (num 4*T) :=
    le_congr (.eqRefl _) (by change _ ⊢[PRAAx] (num 4*S)*m ≐ num 4*(S*m); ipra_ring) (mul_le_mul_right m hi₂)
  have ord : Γ ⊢[PRAAx] lt b (two*(T*H)) :=
    lt_congr (.eqRefl _) (by change _ ⊢[PRAAx] (two*(S*H))*m ≐ two*((S*m)*H); ipra_ring) (Order.mul_lt_mul_right hm hr)
  have hH' := le_trans hH (le_add_left (num 8) J)
  have hz : Γ ⊢[PRAAx] source P o J z := vertex_source P o J T H a b hP ho hT l₁ l₂ (le_of_lt ord) hH'
  have hw : Γ ⊢[PRAAx] source P o J w := vertex_source P o J T H a (succ b) hP ho hT l₁ l₂ ord hH'
  have hStep := step_bound T hT
  have geom : Γ ⊢[PRAAx] distanceBounded w₀ z₀ one T :=
    GaussianRationalReciprocal.bound_congr (step_readback zero T H a b hT).eqSymm (.eqRefl _) (.eqRefl _) hStep
  have pay : Γ ⊢[PRAAx] le (two*T) (unit s) := (binary_length_correct (two*T)).andE₁
  have inv := inverse_ordinate_step_bound (Γ := Γ) T
  have variation := fixed_variation M k o J s T H a (succ b) a b T hM h4 hk ho h hT hH l₁ l₂ ord l₁ l₂ (le_of_lt ord) hT pay geom
  have quot : Γ ⊢[PRAAx] bounded U F one :=
    bounded_radius_mono _ _ _ _ _ (positive_product _ _ (le_refl one) hT) (le_refl one)
      (le_of_eq_add (d := zero) (by change _ ⊢[PRAAx] F*(one*T) ≐ (T*F)*one+zero; ipra_ring))
      (bounded_product _ _ T one F T (le_refl one) hT inv variation)
  have atValue (x : PTm n) (hx : Γ ⊢[PRAAx] source P o J x) :
      Γ ⊢[PRAAx] distanceBounded (scheduled P o J f x) (ap2 nameF s (data P o J x)) one (unit s) :=
    distance_congr (.eqRefl _) (sample_at s P o J x).eqSymm (.eqRefl _) (.eqRefl _) (later_observation s f P o J x hx hStage)
  have alignment := distance_difference_same _ _ _ _ _ _ _ (unit_positive s) (atValue w hw) (atValue z hz)
  have scaled := distance_mul_left_one (unit_positive s) inv alignment
  have boundCost : Γ ⊢[PRAAx] le ((T*(one+one))*one) (two*unit s) :=
    le_congr (by ipra_ring : Γ ⊢[PRAAx] two*T ≐ (T*(one+one))*one) (.eqRefl _)
      (mul_le_mul_left two (le_trans (le_of_eq_add (d := T) (by ipra_ring)) pay))
  have approximation : Γ ⊢[PRAAx] distanceBounded V U two one :=
    distance_radius_mono _ _ _ _ _ _ (unit_positive s) (le_refl one)
      boundCost scaled
  have computed := norm_from_distance_same (le_refl one) approximation quot
  have Taylor := scheduled_derivative_error_at_step P o J f z w (ordinateStep T) (inverseOrdinateStep T) T
    (Common.pos_of_one_le hP) ho hT hz.andE₂.andE₂ hw.andE₂.andE₂
    (step_readback J T H a b hT) hStep (ordinate_step_inverse T hT)
  have refineEq : Γ ⊢[PRAAx] Z ≐ z := centered_vertex_scale J S H i r m hS hm
  have read : Γ ⊢[PRAAx] GaussianRationalHornerDerivative.evaluate C z ≐ Y := by
    ipra_congr (GaussianRationalHornerDerivative.evaluate (var 0) (var 1) : PTm 2)
      with [.eqRefl C,refineEq.eqSymm] using [GaussianRationalHornerDerivative.subst_evaluate]
  have meshPay : Γ ⊢[PRAAx] le B T :=
    le_trans (le_succ_self B) (le_congr (one_mul m) (.eqRefl _) (mul_le_mul_right m hS))
  have err : Γ ⊢[PRAAx] distanceBounded Y V one one :=
    distance_radius_mono _ _ _ _ _ _ hT (le_refl one)
      (le_congr (Common.mul_one_right B).eqSymm (one_mul T).eqSymm meshPay)
      (distance_symmetric _ _ _ _ hT (distance_congr (.eqRefl _) read (.eqRefl _) (.eqRefl _) Taylor))
  exact norm_from_distance_same (le_refl one) err computed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowRealScheduledDerivative
