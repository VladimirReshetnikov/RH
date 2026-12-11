import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightStagePayment
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaNativeReciprocalSchedule

/-! A mesh and clock schedule for the common right-edge column comparison. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightGridSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open GaussianCoefficientNameBounds (unit)
open GaussianRootSchedule (binaryLength binary_length_correct)
open TwistThetaGaussianShiftIdentity (piBound)
open TwistThetaNativeReciprocalSchedule (inverseClock)
open TwistThetaRightCommonBudget (compactDen compactError)
open TwistThetaRightCommonInterval (fineStart)
open TwistThetaRightCutoffPayment (gridDemand native_grid_payment)
open TwistThetaRightStagePayment (spatialCost roundingCost native_stage_payment)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Fine mesh multiplier before imposing its Euler mesh divisibility. -/
def meshDemand (C P R E T z : PTm n) : PTm n :=
  C+num 4*gridDemand C P*spatialCost C R E T z+two*T*C*piBound z

/-- A shared observation clock for finite mesh rounding and the literal
rectangular reciprocal product. -/
def commonClock (C P R E T V : PTm n) : PTm n :=
  inverseClock C P+binaryLength (num 4*gridDemand C P*roundingCost C R E T V)

theorem reciprocal_clock_paid (C P R E T V r : PTm n)
    (h : Γ ⊢[PRAAx] le (commonClock C P R E T V) r) : Γ ⊢[PRAAx] le (inverseClock C P) r :=
  le_trans (le_add_right _ _) h

theorem native_mesh_guard (C P R E T W z : PTm n)
    (h : Γ ⊢[PRAAx] le (meshDemand C P R E T z) W) :
    Γ ⊢[PRAAx] le (two*T*C*piBound z) W :=
  le_trans (le_add_left _ _) h

/-- Choose the time cutoff endpoints, the mesh multiplier, then the
single observation clock. These explicit sizes pay the actual finite
right-edge grid error at any requested reciprocal scale. -/
theorem scheduled_grid_payment (C P R E T W r z : PTm n)
    (hE : Γ ⊢[PRAAx] le one E)
    (head : Γ ⊢[PRAAx] le (num 4*gridDemand C P) E)
    (tail : Γ ⊢[PRAAx] le (num 4*gridDemand C P) T)
    (mesh : Γ ⊢[PRAAx] le (meshDemand C P R E T z) W)
    (clock : Γ ⊢[PRAAx] le (commonClock C P R E T (E*fineStart C W)) r) :
    let V := E*fineStart C W
    let D := compactDen V r r r r
    let F := T*(E*E)
    let A := (E*E+T)*D+compactError C E T V R r r r r z*F
    Γ ⊢[PRAAx] le ((C*(two*A))*P) (F*D) := by
  intro V D F A
  have hFact := Common.one_le_of_pos (Primes.fact_pos (Γ := Γ) C)
  have mesh_le_den : Γ ⊢[PRAAx] le W V := by
    ipra_le! with [hE, hFact] using [V, fineStart]
  have rows_le_den : Γ ⊢[PRAAx] le C V := by
    ipra_le! with [mesh, mesh_le_den] using [meshDemand]
  have spatial : Γ ⊢[PRAAx] le (num 4*gridDemand C P*spatialCost C R E T z) V := by
    ipra_le! with [mesh, mesh_le_den] using [meshDemand]
  let X := num 4*gridDemand C P*roundingCost C R E T V
  have clock_le : Γ ⊢[PRAAx] le (binaryLength X) r := le_trans (le_add_left _ _) clock
  have rounding := le_trans (binary_length_correct (Γ := Γ) X).andE₁
    (GaussianExponentialReference.unit_monotone clock_le)
  exact native_grid_payment C P E T V R r r r r z hE head tail
    (native_stage_payment C P R E T V r z rows_le_den spatial rounding)

#print axioms scheduled_grid_payment

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightGridSchedule
