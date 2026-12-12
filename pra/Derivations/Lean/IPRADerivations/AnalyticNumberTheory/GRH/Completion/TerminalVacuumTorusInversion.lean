import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumTorusMatrix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumTorusPairing
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumFourierSelection
import IPRADerivations.Analysis.Euler.Integration.Decay.GaussianEulerDecayFactorBounds

/-! The original position-first Fourier inversion on a coded torsion
quotient, with independently prescribed observation accuracy. It
also computes a position whose whole observed inner row is nonzero. -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumTorusInversion

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalFubini (columnFirst columnSumBody)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianUniformFiniteSumBound (summandsBounded)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open SpreadFrequencyPairing (inverse)
open TerminalVacuumTorusMatrix (matrix exchange)
open TerminalVacuumTorusPairing (frequencyBody pivotBody zero_frequency nonzero_frequencies)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def time (P D A t : PTm n) :=
  t+binaryLength (pred (pw P D)*A)

def phase (P D A t : PTm n) :=
  phasePrecisionFloor (TerminalVacuumTorusOffDiagonal.precision P D (time P D A t))

def thetaData (P D z x : PTm n) := TerminalVacuumTorusPairing.data P D z x

def matrixData (P D z x A t : PTm n) := TerminalVacuumTorusAverage.data (phase P D A t) P D (thetaData P D z x)

/-- Inversion retains the supplied, signed theta value of each live
translation and the matching computed pairing column. -/
theorem observed_at_clock (B C u : PTm 2) (P D z x A t p : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (accept : Γ ⊢[PRAAx] inverse B C D P z)
    (origin : Γ ⊢[PRAAx] inst2 u zero (thetaData P D z x) ≐ GaussianRationalReciprocal.qone)
    (cap : Γ ⊢[PRAAx] summandsBounded (shiftBody u) (pred (pw P D)) (thetaData P D z x) A one)
    (clock : Γ ⊢[PRAAx] le (phase P D A t) p) :
    let M := pw P D
    let F := matrix (frequencyBody B) u
    Γ ⊢[PRAAx] distanceBounded (columnFirst F M M (TerminalVacuumTorusAverage.data p P D (thetaData P D z x)))
      (naturalPoint M) one (unit t) := by
  intro M F
  let N := pred M
  let b := binaryLength (N*A)
  let k := time P D A t
  let y := thetaData P D z x
  let w := TerminalVacuumTorusAverage.data p P D y
  have count : Γ ⊢[PRAAx] M ≐ succ N := Common.pos_of_one_le (pw_one_le hP D)
  have hz := zero_frequency (Γ := Γ) B P D z x
  have live := nonzero_frequencies B C P D z x hP accept
  have norm := TerminalVacuumTorusAverage.normalization (frequencyBody B) u (pivotBody B)
    P D N y A k p hP hz origin live cap clock
  have trans := exchange (Γ := Γ) (frequencyBody B) u p P D N y
  have shape : Γ ⊢[PRAAx] columnFirst F M M w ≐ columnFirst F (succ N) M w := by
    ipra_congr (columnFirst F (var 0) (var 1) (var 2) : PTm 3)
      with [count,.eqRefl M,.eqRefl w]
      using [GaussianRationalFubini.subst_columnFirst]
  have paid : Γ ⊢[PRAAx] le ((N*A)*unit t) (one*unit k) := by
    have lower := mul_le_mul_right (unit t) (binary_length_correct (Γ := Γ) (N*A)).andE₁
    have exponent : Γ ⊢[PRAAx] unit b*unit t ≐ one*unit k :=
      (mul_comm _ _).eqTrans ((pw_add two t b).eqSymm.eqTrans (one_mul _).eqSymm)
    exact le_congr (.eqRefl _) exponent lower
  have read := distance_congr (shape.eqTrans trans).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) norm
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive k) (unit_positive t) paid read

theorem observed (B C u : PTm 2) (P D z x A t : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (accept : Γ ⊢[PRAAx] inverse B C D P z)
    (origin : Γ ⊢[PRAAx] inst2 u zero (thetaData P D z x) ≐ GaussianRationalReciprocal.qone)
    (cap : Γ ⊢[PRAAx] summandsBounded (shiftBody u) (pred (pw P D)) (thetaData P D z x) A one) :
    let M := pw P D
    let F := matrix (frequencyBody B) u
    Γ ⊢[PRAAx] distanceBounded (columnFirst F M M (matrixData P D z x A t))
      (naturalPoint M) one (unit t) :=
  observed_at_clock B C u P D z x A t (phase P D A t) hP accept origin cap (le_refl _)

/-- The selected position is one of the actual inverse Fourier rows,
with modulus strictly larger than half of the common reference per row. -/
theorem selected (B C u : PTm 2) (P D z x A : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (accept : Γ ⊢[PRAAx] inverse B C D P z)
    (origin : Γ ⊢[PRAAx] inst2 u zero (thetaData P D z x) ≐ GaussianRationalReciprocal.qone)
    (cap : Γ ⊢[PRAAx] summandsBounded (shiftBody u) (pred (pw P D)) (thetaData P D z x) A one) :
    let M := pw P D
    let F := columnSumBody (matrix (frequencyBody B) u)
    let s := pairT M (matrixData P D z x A two)
    let j := TerminalVacuumFourierSelection.chosen F M s M
    Γ ⊢[PRAAx] lt j M ⋏ neg (bounded (inst2 F j s) M (two*M)) := by
  intro M F s j
  have hM : Γ ⊢[PRAAx] le one M := pw_one_le hP D
  have close := observed B C u P D z x A two hP accept origin cap
  have symmetric := GaussianRationalDistanceOrder.distance_symmetric _ _ _ _ (unit_positive two) close
  have center : Γ ⊢[PRAAx] naturalPoint M ≐ radiusPoint M one :=
    GaussianEulerDecayFactorBounds.fraction_is_radius_point M one (le_refl one)
  have near := distance_congr center (.eqRefl _) (.eqRefl _) (show Γ ⊢[PRAAx] unit two ≐ num 4 from by
    unfold unit
    ipra_pow_eq) symmetric
  exact TerminalVacuumFourierSelection.selected F M s M hM hM
    (GaussianRationalDistanceOrder.distance_radius_mono_same (by ipra_le!) hM near)

#print axioms observed
#print axioms selected

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumTorusInversion
