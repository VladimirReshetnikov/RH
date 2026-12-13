import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinarySampleExistence
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleCalibrated

/-! A determinant criterion for ordinary RH using two independent families of calibrated samples. No uniform bound or internal choice of the comparison matrices is required. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHEndpointUnit (cutoff)
open TerminalContext (Uses Consistent close)
open TerminalLatticeSample (Calibrated realize)

def calibratedAt (y : PTm 1) : Prop :=
  let r := (ordinary y).actual cutoff y
  ∀ Ω : Set (Fm PTm 1), Maximal Consistent Ω → r.cofinalGuard r.tailOrder ∈ Ω →
    Nonempty (Calibrated r.movingInputs (movingOrder r.tailOrder) Ω)

theorem samples_of_calibration (y : PTm 1) (h : calibratedAt y) : sampleExists y := by
  let r := (ordinary y).actual cutoff y
  let t := r.tailOrder
  intro Ω max guard
  have use : Uses Ω [r.cofinalGuard t] := by simp [Uses,guard,t,r]
  obtain ⟨w⟩ := h Ω max guard
  have src := r.cofinal_source t
  exact realize w max (close max use src.andE₁) (close max use src.andE₂)
    (close max use (r.cofinal_large t))

theorem rh_of_calibrated_samples (first : calibratedAt cutoff) (second : calibratedAt (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_samples (samples_of_calibration _ first) (samples_of_calibration _ second)

#print axioms samples_of_calibration
#print axioms rh_of_calibrated_samples

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
