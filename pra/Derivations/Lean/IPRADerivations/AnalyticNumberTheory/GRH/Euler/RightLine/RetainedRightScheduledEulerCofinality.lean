import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedRightCofinalRadius
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedRightScheduledEulerComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedRightStridedSchedule

/-! The original scheduled derivative and sampled Euler product compare at any requested dyadic precision. -/

set_option autoImplicit false
set_option maxHeartbeats 660000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightScheduledEulerCofinality

open_ipra
open LeanProofs.IPRA.Analysis
open ChangedLevelPrimeFactor (sampleCost)
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalMetric (distanceBounded qnegative)
open GaussianRootSchedule (binaryLength binary_length_correct subst_binaryLength)
open GeneratedExponentTables (count)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorBudgets (coefficientPrecisionFor)
open RawCharacterPrunedSampling (inputPrecision stridedComparisonCost)
open RetainedEulerCutoffClock (cutoffClock)
open RetainedEulerRectangularComparison (originalProduct)
open RetainedFullReportEvaluatorAgreement (comparisonCost)
open RetainedRightCofinalCosts (elementary_costs_paid)
open RetainedRightCofinalRadius (scheduled_radius_paid)
open RetainedRightScheduledEulerComparison (scheduled_derivative_against_euler_product)
open RetainedRightShortCutoffAlignment (shortSide)
open RetainedRightStridedSchedule (characterPrecision character_guard cutoff cutoff_binary_length cutoff_positive
  cutoff_upper height_guard mesh mesh_guard mesh_lower mesh_upper phase_guard precision refinement short_side_power
  source_guards stage)
open RetainedTaylorDegreeBudget (magnitude outerNumerator)
open RetainedTaylorEvaluationName (clock)
open RetainedTaylorHornerRefinement (tableAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The geometric data and the literal numerator bounds start the
common dyadic schedule at a precision sufficient for the given report. -/
def reserve (s q J S H : PTm n) : PTm n :=
  let R := outerNumerator J
  let obs := comparisonCost q J H+stridedComparisonCost q H (num 16)
  let deriv := magnitude q J*R*R*R
  let geom := binaryLength q+(binaryLength H+binaryLength S)
  let costs := binaryLength obs+(binaryLength deriv+binaryLength sampleCost)
  s+num 32+(geom+costs)

/-- At the fixed original right-edge vertex, the actual scheduled
Taylor derivative and the negative product of the actual finite Euler
and Dirichlet heads are within the requested dyadic unit. Every numerical
clock and refinement is computed from the original report and tolerance. -/
theorem scheduled_derivative_at_cofinal_clock (s q o J S H j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] lt j (two*(S*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    let L := reserve s q J S H
    let u := stage L
    let p := precision L
    let T := mesh S L
    let i := j*refinement L
    let M := cutoff q L
    let X := succ (pred M)
    let K := cutoffClock X (inputPrecision u M) p i (T*H) T
    let k := clock u
    let F := tableAt q o J k (coefficientPrecisionFor q J k)
    Γ ⊢[PRAAx] distanceBounded
      (GaussianRationalHornerDerivative.evaluate F (centeredVertex J S H (two*S) j))
      (qnegative (originalProduct q o (characterPrecision L) p K p i (T*H) T X)) one (unit s) := by
  intro L u p T i M X K k F
  let R := outerNumerator J
  let Ct := comparisonCost q J H
  let Cr := stridedComparisonCost q H (num 16)
  let derivative := magnitude q J*R*R*R
  have base : Γ ⊢[PRAAx] le (s+num 32) L := by ipra_le! using [L, reserve]
  have qL : Γ ⊢[PRAAx] le (binaryLength q) L := by ipra_le! using [L, reserve]
  have hXEq : Γ ⊢[PRAAx] M ≐ X := Common.pos_of_one_le (cutoff_positive q L hq)
  have bin : Γ ⊢[PRAAx] binaryLength M ≐ binaryLength X := by
    ipra_congr (binaryLength (var 0) : PTm 1) with [hXEq] using [subst_binaryLength]
  have hX : Γ ⊢[PRAAx] le X (unit (num 257*L)) :=
    le_congr hXEq (.eqRefl _) (cutoff_upper q L qL)
  have hB : Γ ⊢[PRAAx] le (binaryLength X) (num 257*L) :=
    le_congr bin (.eqRefl _) (cutoff_binary_length q L qL)
  have hObs := le_trans (binary_length_correct (Ct+Cr)).andE₁
    (unit_monotone (show Γ ⊢[PRAAx] le (binaryLength (Ct+Cr)) L by ipra_le! using [L, Ct, Cr, reserve]))
  have hDeriv := le_trans (binary_length_correct derivative).andE₁
    (unit_monotone (show Γ ⊢[PRAAx] le (binaryLength derivative) L by ipra_le! using [L, derivative, R, reserve]))
  have hSample := le_trans (binary_length_correct (sampleCost : PTm n)).andE₁
    (unit_monotone (show Γ ⊢[PRAAx] le (binaryLength (sampleCost : PTm n)) L by ipra_le! using [L, reserve]))
  ipra_rcases elementary_costs_paid s L T X (binaryLength X) Ct Cr derivative base
    (mesh_lower S L hS) (mesh_upper S L (by ipra_le! using [L, reserve])) hX hB hObs hDeriv hSample
    as ⟨c1, c2, c3, c4⟩
  have paid := scheduled_radius_paid s T X (binaryLength X) (shortSide u) p u Ct Cr derivative
    c1 c2 c3 (by ipra_le! with [c4, short_side_power (Γ := Γ) L])
  have finite := scheduled_derivative_against_euler_product u u q o J (characterPrecision L) p S H j
    (refinement L) (source_guards q o S L hq ho hS (by ipra_le! using [L, reserve]))
    (character_guard L) hS (by ipra_pos) hj hH (le_refl u)
    (height_guard q H L hq (by ipra_le! using [L, reserve])) (phase_guard q L qL)
    (mesh_guard q S L hS qL (by ipra_le! using [L, reserve]))
  refine distance_radius_mono _ _ _ _ one (unit s) ?_ (by ipra_pos) ?_ finite
  · ipra_pos
  · exact le_congr (.eqRefl _) (one_mul _).eqSymm paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightScheduledEulerCofinality
