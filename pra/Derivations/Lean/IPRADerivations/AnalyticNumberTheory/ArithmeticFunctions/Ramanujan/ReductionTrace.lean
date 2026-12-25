import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.SlackRemoval.GaussianCanonicalEquality
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.ReductionNodes

/-! Eliminate the numerical phase error by the rational code separation theorem.
The result is an exact Ramanujan trace identity for every shifted column. -/

set_option autoImplicit false
set_option maxHeartbeats 235000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_symmetric)
open GaussianRationalMetric (distanceBounded qsub qsub_canonical)
open GaussianCoefficientNameBounds (unit unit_positive)
open TerminalVacuumCyclotomicHornerTrace (arithmetic subst_arithmetic)
open TerminalVacuumCyclotomicCompactTrace (power_trace_eq)
open GaussianRationalFiniteSum (sum_canonical)
open TerminalVacuumCyclotomicCofactorCap (coefficientCap)
open TerminalVacuumRamanujanSchedule (phase)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def price (P j b : PTm n) :=
  let M := succ (degree P b)*coefficientCap (shifted P j b)
  (phi P*M + M) + (phi P*penalty P j b + one)

def phaseClock (P j b t : PTm n) :=
  (TerminalVacuumCyclotomicPowers.clock (degree P b) t + phase P t) + precision P j b t

theorem approximation (k j b p t : PTm n)
    (late : Γ ⊢[PRAAx] le (phaseClock (succ k) j b t) p) :
    let P := succ k
    Γ ⊢[PRAAx] distanceBounded (actual P j b) (arithmetic P (j+b)) (price P j b) (unit t) := by
  intro P
  let N := degree P b
  let C := shifted P j b
  let A := coefficientCap C
  have hP := Common.one_le_succ (Γ := Γ) k
  have u := unit_positive (Γ := Γ) t
  have left : Γ ⊢[PRAAx] le (TerminalVacuumCyclotomicPowers.clock N t + phase P t) p :=
    le_trans (le_add_right _ _) late
  have clock₀ := le_trans (le_add_left _ _) left
  have len := shifted_size P j b hP
  have caps := TerminalVacuumCyclotomicComputedProduct.coefficient_rows C N A len (le_refl _)
  have exactSide := TerminalVacuumCyclotomicHornerTrace.sampled_trace C N p P A t len hP
    (le_trans (le_add_right _ _) left) clock₀ caps
  have obs := summed k j b p t (le_trans (le_add_left _ _) late)
  have raw := TerminalVacuumRamanujanTrace.observed_at p P (j+b) t hP clock₀
  have right := distance_congr (power_trace_eq _ _ _ hP).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) raw
  exact distance_triangle_same _ _ _ _ _ _ u (distance_symmetric _ _ _ _ u exactSide)
    (distance_triangle_same _ _ _ _ _ _ u obs right)

theorem exact_shift (k j b : PTm n) :
    let P := succ k
    Γ ⊢[PRAAx] actual P j b ≐ arithmetic P (j+b) := by
  intro P
  let D := qsub (actual P j b) (arithmetic P (j+b))
  let t := GaussianRationalSlackRemoval.precision D zero one (price P j b)
  exact remove (sum_canonical _ _ _) (qsub_canonical _ _)
    (approximation k j b (phaseClock P j b t) t (le_refl _))

variable {q : PTm n}

theorem exact_at (j b : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] actual q j b ≐ arithmetic q (j+b) := by
  ipra_rw [Common.pos_of_one_le hq] using [subst_actual,subst_arithmetic]
  exact exact_shift _ _ _

#print axioms exact_shift
#print axioms exact_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction
