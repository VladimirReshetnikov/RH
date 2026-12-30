import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.TerminalVacuumCyclotomicOrbitTrace
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.ShiftedTrace
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.TerminalVacuumZetaCoordinate

/-! The original negative trace coordinate is computed from the
rational companion orbit and agrees exactly with the native arithmetic
evaluator. Its phase observation permits any unit-labelled generator. -/

set_option autoImplicit false
set_option maxHeartbeats 160000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicOriginalCoordinate

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open GaussianCoefficientNameBounds (unit)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianPolynomialMonicCompanion (rowShape values_length)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum_index_congr)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded qnegative)
open GaussianRationalSyntheticDivision (qmul_congr)
open TerminalVacuumCyclotomicCofactorCap (coefficientCap)
open TerminalVacuumCyclotomicEmbeddingTrace (coefficients degree)
open TerminalVacuumCyclotomicEvaluation (coeffBody)
open TerminalVacuumCyclotomicMultiplicationTrace (matrixTrace)
open TerminalVacuumCyclotomicOrbit (rows)
open TerminalVacuumCyclotomicOrbitTrace (source_length)
open TerminalVacuumZetaCoordinate (coordinate numerator observedCoordinateAtUnit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def matrixCoordinate (G P k : PTm n) :=
  qmul (qnegative (radiusPoint one P)) (matrixTrace (rows G P (monus P k)) P)

def originalCoordinate (G P k : PTm n) :=
  coordinate coeffBody P k (phi P) (pairT (coefficients G P) (degree P))

private theorem degree_length (G P : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] phi P ≐ succ (degree P) :=
  (values_length _ _ _ : Γ ⊢[PRAAx] LeanProofs.IPRA.Foundations.SequenceComposition.length (coefficients G P) ≐ phi P).eqSymm.eqTrans
    (source_length G P hP)

/-- The exact shifted arithmetic numerator is the trace of the
actual companion multiplication matrix at the inverse power. -/
theorem numerator_eq (b G k : PTm n) (hG : Γ ⊢[PRAAx] rowShape G (phi (succ b)) zero)
    (hk : Γ ⊢[PRAAx] le k (succ b)) :
    let P := succ b
    Γ ⊢[PRAAx] matrixTrace (rows G P (monus P k)) P ≐ numerator coeffBody P k (phi P)
      (pairT (coefficients G P) (degree P)) := by
  intro P
  let j := monus P k
  let C := coefficients G P
  let N := degree P
  have hP := Common.one_le_succ (Γ := Γ) b
  have trace := TerminalVacuumCyclotomicOrbitTrace.exact_trace b G j hG
  have shift := TerminalVacuumCyclotomicShiftedTrace.trace_shift C N P k (source_length G P hP) hk
  have count : Γ ⊢[PRAAx] numerator coeffBody P k (succ N) (pairT C N) ≐ numerator coeffBody P k (phi P) (pairT C N) :=
    sum_index_congr _ (degree_length G P hP).eqSymm (.eqRefl _)
  exact trace.eqTrans (shift.eqTrans count)

/-- The original arithmetic evaluator returns the negative trace
of multiplication by G·Y^(P−k), divided by the conductor. -/
theorem coordinate_eq (b G k : PTm n) (hG : Γ ⊢[PRAAx] rowShape G (phi (succ b)) zero)
    (hk : Γ ⊢[PRAAx] le k (succ b)) :
    Γ ⊢[PRAAx] matrixCoordinate G (succ b) k ≐ originalCoordinate G (succ b) k :=
  qmul_congr (.eqRefl _) (numerator_eq b G k hG hk)

/-- The normalized sampled coordinate converges to that exact matrix
trace for each primitive generator phase, with a computed coefficient cap. -/
theorem observed_at_unit (b G k a t : PTm n)
    (hG : Γ ⊢[PRAAx] rowShape G (phi (succ b)) zero) (hk : Γ ⊢[PRAAx] le k (succ b))
    (cop : Γ ⊢[PRAAx] gcd (succ b) a ≐ one) :
    let P := succ b
    let C := coefficients G P
    Γ ⊢[PRAAx] distanceBounded (observedCoordinateAtUnit coeffBody P a k (phi P) (pairT C (degree P)) t)
      (matrixCoordinate G P k) (phi P*coefficientCap C) (P*unit t) := by
  intro P C
  let N := degree P
  let A := coefficientCap C
  have hP := Common.one_le_succ (Γ := Γ) b
  have caps := TerminalVacuumCyclotomicComputedProduct.coefficient_rows C N A (source_length G P hP) (le_refl _)
  have phaseCaps : Γ ⊢[PRAAx] GaussianUniformFiniteSumBound.summandsBounded coeffBody (phi P) (pairT C N) A one := by
    have count : Γ ⊢[PRAAx] succ N ≐ phi P := (degree_length G P hP).eqSymm
    ipra_eqSubst (GaussianUniformFiniteSumBound.summandsBounded coeffBody (var 0)
      (Syn.shift (pairT C N)) (Syn.shift A) one : Fm PTm (n+1)) using count,caps
  exact distance_congr (.eqRefl _) (coordinate_eq b G k hG hk).eqSymm (.eqRefl _) (.eqRefl _)
    (TerminalVacuumZetaCoordinate.observed_coordinate_at_unit coeffBody P a k (phi P) (pairT C N) A t hP cop phaseCaps)

#print axioms numerator_eq
#print axioms coordinate_eq
#print axioms observed_at_unit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicOriginalCoordinate
