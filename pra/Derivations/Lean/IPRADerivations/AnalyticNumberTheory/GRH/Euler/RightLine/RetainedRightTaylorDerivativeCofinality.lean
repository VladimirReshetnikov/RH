import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedRightTaylorDerivativeStability
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedRightScheduledEulerCofinality

/-! Later Taylor derivative stages agree at the actual finite comparison's clock. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightTaylorDerivativeCofinality

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalMetric (distanceBounded)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (count)
open QuadraticRightBoxGrid (centeredVertex)
open RetainedRightCofinalCosts (mul_unit_bound)
open RetainedRightScheduledEulerCofinality (reserve)
open RetainedRightStridedSchedule (mesh mesh_lower mesh_upper refinement stage)
open RetainedRightTaylorDerivativeStability (derivative scheduled_derivatives_distance)
open RetainedTaylorDegreeBudget (magnitude outerNumerator)
open RetainedTaylorEvaluationName (clock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- This is the very derivative stage used by the cofinal finite
Taylor-to-Euler comparison. -/
def derivativeClock (s q J S H : PTm n) : PTm n :=
  clock (stage (reserve s q J S H))

/-- The reference stage of the finite cofinal comparison is already
late enough to approximate any two later derivative stages at the
original query to the requested dyadic unit. -/
theorem derivatives_at_later_clocks (s q o J k l S H j : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] lt j (two*(S*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hk : Γ ⊢[PRAAx] le (derivativeClock s q J S H) k)
    (hl : Γ ⊢[PRAAx] le (derivativeClock s q J S H) l) :
    let z := centeredVertex J S H (two*S) j
    Γ ⊢[PRAAx] distanceBounded (derivative q o J k z) (derivative q o J l z) one (unit s) := by
  intro z
  let R := outerNumerator J
  let M := magnitude q J*R*R*R
  let L := reserve s q J S H
  let v := stage L
  let T := mesh S L
  have SL : Γ ⊢[PRAAx] le (binaryLength S) L := by ipra_le! using [L, reserve]
  have ML : Γ ⊢[PRAAx] le (binaryLength M) L := by ipra_le! using [L, reserve, M, R]
  have hM := le_trans (binary_length_correct M).andE₁ (unit_monotone ML)
  have hFast : Γ ⊢[PRAAx] le (unit (succ s)) (unit L) := unit_monotone (by ipra_le! using [L, reserve])
  have hFour : Γ ⊢[PRAAx] le (num 4) (unit L) := by
    have h2 : Γ ⊢[PRAAx] unit two ≐ num 4 := pw_numeral 2 2
    have hm := unit_monotone (by ipra_le! using [L, reserve] : Γ ⊢[PRAAx] le two L)
    ipra_le! with [h2, hm]
  have hTwo : Γ ⊢[PRAAx] le two (unit L) := by ipra_le! with [hFour]
  have sampleCostPaid : Γ ⊢[PRAAx] le (num 4*T*unit (succ s)) (unit v) := by
    have fixed : Γ ⊢[PRAAx] le (num 4*T) (unit (num 6*L)) :=
      mul_unit_bound hFour (mesh_upper S L SL) (by ipra_ring)
    have paid : Γ ⊢[PRAAx] le (num 4*T*unit (succ s)) (unit (num 7*L)) :=
      mul_unit_bound fixed hFast (by ipra_ring)
    exact le_trans paid (unit_monotone (by ipra_le! using [v, stage]))
  have meshCostPaid : Γ ⊢[PRAAx] le ((M+M)*unit (succ s)) T := by
    have fixed : Γ ⊢[PRAAx] le (M+M) (unit (num 2*L)) :=
      le_congr (by ipra_ring) (.eqRefl _) (mul_unit_bound hTwo hM (by ipra_ring))
    have paid : Γ ⊢[PRAAx] le ((M+M)*unit (succ s)) (unit (num 3*L)) :=
      mul_unit_bound fixed hFast (by ipra_ring)
    exact le_trans paid (le_trans (unit_monotone (by ipra_le!)) (mesh_lower S L hS))
  have paid : Γ ⊢[PRAAx] le ((num 4*T*T+(M+M)*unit v)*unit s) (one*(unit v*T)) :=
    Common.mul_cancel_le (by ipra_pos : Γ ⊢[PRAAx] le one two) (by
      ipra_le! with [sampleCostPaid, meshCostPaid, pw_succ (Γ := Γ) two s] using [R, M, L, v, T, unit])
  exact distance_radius_mono _ _ _ _ one (unit s) (by ipra_pos with [hS] using [T, mesh, refinement, unit])
    (by ipra_pos using [unit]) paid
    (scheduled_derivatives_distance v q o J k l S H j (refinement L) hq ho hS
      (by ipra_pos using [refinement, unit]) hj hH hk hl)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightTaylorDerivativeCofinality
