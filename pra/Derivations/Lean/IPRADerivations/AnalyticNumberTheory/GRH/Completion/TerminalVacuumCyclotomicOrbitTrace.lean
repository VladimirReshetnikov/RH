import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumCyclotomicOrbit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumCyclotomicMultiplicationTrace
import IPRADerivations.Analysis.Polynomials.Representation.GaussianRationalRightPadding

/-! The trace of multiplication by an actual companion-orbit element
can be read from the unreduced polynomial. The proof pays a finite
sample comparison and removes the error at a computed precision. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicOrbitTrace

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape values_length)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalHorner (evaluate subst_evaluate)
open GaussianRationalMetric (distanceBounded qsub qsub_canonical)
open GaussianRationalRightPadding (pad subst_pad pad_length evaluate_pad)
open GaussianRationalSlackRemoval (slack precision slack_removal_at)
open GaussianTranslatedNonconstant (recode_eq)
open TerminalVacuumCyclotomicCofactorCap (coefficientCap)
open TerminalVacuumCyclotomicEmbeddingTrace (coefficients subst_coefficients degree)
open TerminalVacuumCyclotomicHornerTrace (sampled horner_at hornerTerm exactTrace)
open TerminalVacuumCyclotomicMultiplicationTrace (matrixTrace arithmeticTrace)
open TerminalVacuumCyclotomicOrbit (rows subst_rows error subst_error)
open TerminalVacuumCyclotomicPrimitiveLabels (label unit_label)
open TerminalVacuumCyclotomicPrimitiveNodes (nodes generator_at)
open TerminalVacuumCyclotomicResidualClock (clock)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def padded (G P j : PTm n) := pad (coefficients G P) j
def paddedDegree (P j : PTm n) := degree P+j
def paddedCost (G P j : PTm n) := succ (paddedDegree P j)*coefficientCap (padded G P j)
def charge (G P j : PTm n) := one+phi P*error G P j+(phi P*paddedCost G P j+paddedCost G P j)
def observation (G P j t : PTm n) :=
  (clock P t+TerminalVacuumCyclotomicEmbeddingTrace.clock (rows G P j) P t)+
    (TerminalVacuumCyclotomicPowers.clock (paddedDegree P j) t+TerminalVacuumRamanujanSchedule.phase P t)

ipra_subst padded [subst_pad,subst_coefficients]

theorem source_length (G P : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] length (coefficients G P) ≐ succ (degree P) := by
  have positive := AnalyticNumberTheory.Order.phi_pos (Common.pos_of_one_le hP)
  exact (values_length _ _ _).eqTrans (Common.pos_of_one_le (Common.one_le_of_pos positive))

private theorem padded_length (G P j : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] length (padded G P j) ≐ succ (paddedDegree P j) :=
  (pad_length _ _).eqTrans ((congrAdd (source_length G P hP) (.eqRefl j)).eqTrans
    (by unfold paddedDegree; ipra_ring))

private theorem evaluate_congr (C z w : PTm n) (eq : Γ ⊢[PRAAx] z ≐ w) :
    Γ ⊢[PRAAx] evaluate C z ≐ evaluate C w := by
  ipra_congr (evaluate (var 0) (var 1) : PTm 2) with [.eqRefl C,eq] using [subst_evaluate]

private theorem at_node (k G j p t i : PTm n)
    (hG : Γ ⊢[PRAAx] rowShape G (phi (succ k)) zero)
    (late : Γ ⊢[PRAAx] le (clock (succ k) t) p) (hi : Γ ⊢[PRAAx] lt i (phi (succ k))) :
    let P := succ k
    let y := entry (nodes p P) i
    Γ ⊢[PRAAx] distanceBounded (evaluate (padded G P j) y) (evaluate (coefficients (rows G P j) P) y)
      (error G P j) (unit t) := by
  intro P y
  let a := label P i
  let z := TerminalVacuumCyclotomicPowers.generator p P a
  have hp := Common.one_le_succ (Γ := Γ) k
  have read := generator_at p P i hp hi
  have same := (evaluate_congr (padded G P j) y z read).eqTrans (evaluate_pad (coefficients G P) z j)
  have right := evaluate_congr (coefficients (rows G P j) P) y z read
  exact distance_congr same.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _)
    (TerminalVacuumCyclotomicOrbit.value_distance k G j p a t hG (unit_label P i hp hi) late)

theorem sampled_distance (k G j p t : PTm n) (hG : Γ ⊢[PRAAx] rowShape G (phi (succ k)) zero)
    (late : Γ ⊢[PRAAx] le (clock (succ k) t) p) :
    let P := succ k
    Γ ⊢[PRAAx] distanceBounded (sampled (padded G P j) p P) (sampled (coefficients (rows G P j) P) p P)
      (phi P*error G P j) (unit t) := by
  intro P
  ipra_qsum_dist (error G P j) (unit t) [hi] with [hG,late] using
    [P,sampled,subst_padded,subst_coefficients,subst_rows,subst_error,subst_unit,phi,subst_ap2,
      subst_rowShape,TerminalVacuumCyclotomicNativeResidual.subst_clock]
  ipra_scope i sh Δ shifting [k,G,j,p,t]
  let P' := succ k'
  exact distance_congr (horner_at (padded G' P' j') p' P' i).eqSymm
    (horner_at (coefficients (rows G' P' j') P') p' P' i).eqSymm (.eqRefl _) (.eqRefl _)
    (at_node k' G' j' p' t' i hG late hi)

/-- The actual orbit trace approximates the shifted arithmetic trace at
a combined phase clock. The error numerator is independent of that clock. -/
theorem observed (k G j p t : PTm n) (hG : Γ ⊢[PRAAx] rowShape G (phi (succ k)) zero)
    (late : Γ ⊢[PRAAx] le (observation G (succ k) j t) p) :
    let P := succ k
    Γ ⊢[PRAAx] distanceBounded (matrixTrace (rows G P j) P) (exactTrace (padded G P j) (paddedDegree P j) P)
      (charge G P j) (unit t) := by
  intro P
  let O := rows G P j
  let A := coefficientCap (padded G P j)
  let N := paddedDegree P j
  let C := padded G P j
  have hP := Common.one_le_succ (Γ := Γ) k
  have hO := TerminalVacuumCyclotomicOrbit.row_shape G P j hP hG
  have stable := TerminalVacuumCyclotomicMultiplicationTrace.exact_trace k O hO
  have H₁ : Γ ⊢[PRAAx] le (clock P t+TerminalVacuumCyclotomicEmbeddingTrace.clock O P t) p :=
    le_trans (le_add_right _ _) late
  have H₂ : Γ ⊢[PRAAx] le (TerminalVacuumCyclotomicPowers.clock N t+TerminalVacuumRamanujanSchedule.phase P t) p :=
    le_trans (le_add_left _ _) late
  have near := TerminalVacuumCyclotomicEmbeddingTrace.observed_trace O p P t hP (le_trans (le_add_left _ _) H₁)
  have face := distance_congr (TerminalVacuumCyclotomicEmbeddingTrace.diagonal_read O p P) stable.eqSymm (.eqRefl _) (.eqRefl _) near
  have u := unit_positive (Γ := Γ) t
  have towardOrbit := sampled_distance k G j p t hG (le_trans (le_add_right _ _) H₁)
  have fromMatrix := distance_symmetric _ _ _ _ u face
  have towardPad := distance_symmetric _ _ _ _ u towardOrbit
  have len := padded_length G P j hP
  have caps := TerminalVacuumCyclotomicComputedProduct.coefficient_rows C N A len (le_refl _)
  have arithmetic := TerminalVacuumCyclotomicHornerTrace.sampled_trace C N p P A t len hP
    (le_trans (le_add_right _ _) H₂) (le_trans (le_add_left _ _) H₂) caps
  exact distance_triangle_same _ _ _ _ _ _ u (distance_triangle_same _ _ _ _ _ _ u fromMatrix towardPad) arithmetic

/-- Exact native multiplication trace of the rational companion orbit. -/
theorem exact_trace (k G j : PTm n) (hG : Γ ⊢[PRAAx] rowShape G (phi (succ k)) zero) :
    let P := succ k
    Γ ⊢[PRAAx] matrixTrace (rows G P j) P ≐ exactTrace (padded G P j) (paddedDegree P j) P := by
  intro P
  let U := matrixTrace (rows G P j) P
  let V := exactTrace (padded G P j) (paddedDegree P j) P
  let D := qsub U V
  let C := charge G P j
  let t := precision D zero one C
  have near := observed k G j (observation G P j t) t hG (le_refl _)
  have guard : Γ ⊢[PRAAx] slack D zero one C t :=
    GaussianRationalReciprocal.bound_congr (.eqRefl _) (by ipra_ring)
      (show Γ ⊢[PRAAx] pw two t ≐ one*pw two t from (one_mul _).eqSymm) near
  have vanish := slack_removal_at D zero one C (le_refl _) guard
  have norm := GaussianRationalMetric.bounded_zero_norm D (GaussianRationalL1.rawGaussian D) (GaussianRationalL1.rawDen D)
    one (GaussianRationalL1.raw_den_positive D) (le_refl _) (GaussianRationalL1.raw_represents D) vanish
  have diff := GaussianRationalFiniteRoots.canonical_zero_of_norm_zero D (qsub_canonical U V) norm
  have same := (GaussianRationalValueEquality.recode_eq_iff_difference_zero U V).iffMpr diff
  exact (recode_eq U (sum_canonical _ _ _)).eqSymm.eqTrans (same.eqTrans (recode_eq V (sum_canonical _ _ _)))

#print axioms exact_trace

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicOrbitTrace
