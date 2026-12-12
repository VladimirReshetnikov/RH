import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Right.RetainedRightContourRootSum
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower
import IPRADerivations.Analysis.Names.Differences.GaussianNamedDifference
import IPRADerivations.Analysis.Names.Scaling.GaussianNamedNaturalScale
import IPRADerivations.Analysis.Integration.RiemannSums.GaussianRationalRiemannRefinement

/-!
# Quantitative phase precision of the actual sampled right-contour weights
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightContourKernelError

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RetainedRightContourRootSum (kernel rowWeight rowCount contourStep weightRows weight_lookup
  kernelDenominator kernel_denominator_lower)
open GaussianRationalHorner (ofGaussian_represents)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalRoundedPower (distance_mul_left distance_mul_left_one)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalNaturalScale (natScale natScale_as_product)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalSumSegments (segment segment_lookup subst_segment)
open GaussianRationalRiemannRefinement (sum_distance)
open QuarticTaylorBudgets (strictBinaryLength)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Sum of the two exact cubic multipliers of the phase samples. -/
def phaseBudget (y h : PTm n) : PTm n := pw (y+h) (num 3)+pw y (num 3)

/-- Positive denominator for the resulting right-row phase error. -/
def phaseDenominator (h S p : PTm n) : PTm n := S*(num 6*h*unit p)

ipra_subst phaseBudget
ipra_subst phaseDenominator

private theorem cubic_phase_later (p t N S H j : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hpt : Γ ⊢[PRAAx] le p t) :
    Γ ⊢[PRAAx] distanceBounded
      (natScale (pw N (num 3)) (ComplexPhase.sample t N (S*H) j S))
      (natScale (pw N (num 3)) (ComplexPhase.sample p N (S*H) j S)) (pw N (num 3)) (unit p) := by
  let a := pw N (num 3)
  let u := ComplexPhase.sample t N (S*H) j S
  let v := ComplexPhase.sample p N (S*H) j S
  exact distance_congr (natScale_as_product a u).eqSymm (natScale_as_product a v).eqSymm
    (Common.mul_one_right a) (.eqRefl _)
    (distance_mul_left_one (unit_positive p) (GaussianNamedNaturalScale.natural_point_bound a)
      (ComplexPhase.later_error p t N (S*H) j S hN hpt))

theorem kernel_later (p t y h S H j : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (hpt : Γ ⊢[PRAAx] le p t) :
    Γ ⊢[PRAAx] distanceBounded (kernel t y h S H j) (kernel p y h S H j)
      (phaseBudget y h) (num 6*h*unit p) := by
  let D := kernelDenominator h S H j
  let U := phaseBudget y h
  let f := fun s N => natScale (pw N (num 3)) (ComplexPhase.sample s N (S*H) j S)
  let a := GaussianRationalMetric.qsub (f t (y+h)) (f t y)
  let b := GaussianRationalMetric.qsub (f p (y+h)) (f p y)
  have diff : Γ ⊢[PRAAx] distanceBounded a b U (unit p) :=
    GaussianNamedDifference.difference_distance _ _ _ _ _ _ _ (unit_positive p)
      (cubic_phase_later p t (y+h) S H j (by ipra_pos) hpt) (cubic_phase_later p t y S H j hy hpt)
  have h₆h : Γ ⊢[PRAAx] le one (num 6*h) := by ipra_pos
  have recip : Γ ⊢[PRAAx] bounded (reciprocal D) one (num 6*h) :=
    GaussianRationalLowerBounds.inverse_bound _ _ _ h₆h (le_refl one) (kernel_denominator_lower h S H j hS)
  exact distance_congr (GaussianRationalPowerAlgebra.qmul_commutative (reciprocal D) a)
    (GaussianRationalPowerAlgebra.qmul_commutative (reciprocal D) b) (one_mul U) (.eqRefl _)
    (distance_mul_left h₆h (unit_positive p) recip diff)

theorem contour_step_bound (S : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] bounded (contourStep S) one S := by
  let I := ComplexPhase.numerator (one : PTm n) zero
  have e : Γ ⊢[PRAAx] ComplexLogarithmRemainder.normSq I ≐ one := by
    apply deriveNat
    dsimp only [I,ComplexPhase.numerator]
    rw [ComplexLogarithmRemainder.normSq_code,ZT.toZ_ofNat,ZT.toZ]
    ipra_simps
    ring
  exact GaussianRationalMetric.bounded_of_same_denominator hS (ofGaussian_represents I S hS)
    (le_congr e.eqSymm (one_mul one).eqSymm (le_refl one))

/-- At each literal row, additional phase precision changes the oriented
weight by at most (Y³+y³)/(6h S 2^p). -/
theorem weight_later (p t y h S H j : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (hpt : Γ ⊢[PRAAx] le p t) :
    Γ ⊢[PRAAx] distanceBounded (rowWeight t y h S H j) (rowWeight p y h S H j)
      (phaseBudget y h) (phaseDenominator h S p) := by
  have hd : Γ ⊢[PRAAx] le one (num 6*h*unit p) := by ipra_pos
  exact distance_congr (.eqRefl _) (.eqRefl _) (one_mul _) (.eqRefl _)
    (distance_mul_left hS hd (contour_step_bound S hS) (kernel_later p t y h S H j hy hh hS hpt))


private def tableBody : PTm 2 := entry (var 1) (var 0)

private theorem table_body_at (C i : PTm n) : inst2 tableBody i C = entry C i := by
  simp only [inst2,tableBody,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

/-- The exact sum of the oriented sampled weights of a contiguous window
of the original right mesh. -/
def windowWeight (p y h S H a M : PTm n) : PTm n :=
  GaussianRationalFiniteSum.sum tableBody M (segment (weightRows p y h S H) a M)

/-- Phase retiming changes a literal window sum by no more than the row
error multiplied by the exact count of sampled rows. -/
theorem window_later (p t y h S H a M : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (hpt : Γ ⊢[PRAAx] le p t)
    (hbox : Γ ⊢[PRAAx] le (a+M) (rowCount S H)) :
    Γ ⊢[PRAAx] distanceBounded (windowWeight t y h S H a M) (windowWeight p y h S H a M)
      (M*phaseBudget y h) (phaseDenominator h S p) := by
  apply sum_distance tableBody tableBody M _ _ (phaseBudget y h) (phaseDenominator h S p)
    (by ipra_pos using [phaseDenominator])
  ipra_enter [hi] with [hy' := hy, hh' := hh, hS' := hS, hpt' := hpt, box := hbox]
    using [table_body_at, subst_segment, RetainedRightContourRootSum.subst_weightRows,
      RetainedRightContourRootSum.subst_rowCount, subst_phaseBudget, subst_phaseDenominator]
  have hj := le_trans (le_congr (add_succ _ (var 0)) (.eqRefl _) (add_le_add_left _ hi)) box
  have e (u : PTm n) := (segment_lookup (weightRows (Syn.shift u) (Syn.shift y) (Syn.shift h) _ _) _ _ _ hi).eqTrans
    (weight_lookup _ _ _ _ _ _ hj)
  exact distance_congr (e t).eqSymm (e p).eqSymm (.eqRefl _) (.eqRefl _)
    (weight_later _ _ _ _ _ _ _ hy' hh' hS' hpt')

/-- Phase precision sufficient for a unit dyadic error on the entire
selected rational height window, with no dependence on the mesh count. -/
def phaseClock (v y h H : PTm n) : PTm n := v+strictBinaryLength (two*H*phaseBudget y h)

/-- Explicit reindexing of the original phase sampler pays one requested
dyadic unit across the actual window from −U/S to U/S. -/
theorem height_window_precision (v t y h S H U : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (hU : Γ ⊢[PRAAx] le U (S*H))
    (ht : Γ ⊢[PRAAx] le (phaseClock v y h H) t) :
    let a := monus (S*H) U
    let M := two*U
    Γ ⊢[PRAAx] distanceBounded (windowWeight t y h S H a M)
      (windowWeight (phaseClock v y h H) y h S H a M) one (unit v) := by
  intro a M
  let A := two*H*phaseBudget y h
  let p := phaseClock v y h H
  have hbox : Γ ⊢[PRAAx] le (a+M) (rowCount S H) := by ipra_le! with [eq_add_of_le hU] using [a, M, rowCount]
  have hbin : Γ ⊢[PRAAx] le A (unit (strictBinaryLength A)) := by
    ipra_le! with [Common.le_add_monus (Γ := Γ) A one, (GaussianRootSchedule.binary_length_correct (two+monus A one)).andE₁]
      using [strictBinaryLength, unit]
  have hp : Γ ⊢[PRAAx] le (A*unit v) (unit p) :=
    le_congr (.eqRefl _) (by ipra_pow_eq using [p, phaseClock, A, unit]) (mul_le_mul_right (unit v) hbin)
  have hspan : Γ ⊢[PRAAx] le (M*phaseBudget y h*unit v) (S*unit p) :=
    le_trans (by ipra_le! with [hU] using [M, A]) (mul_le_mul_left S hp)
  ipra_radius_mono window_later p t y h S H a M hy hh hS ht hbox with [hspan] using [phaseDenominator]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightContourKernelError
