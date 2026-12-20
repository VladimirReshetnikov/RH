import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryCalibratedSamples
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelScalar
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelGuard

/-! It suffices to find calibrated samples at actual points of countable PRA models. The witnesses are allowed to depend on the model and the point. Completeness is used only after removing the witnesses from the near-row estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHEndpointUnit (cutoff)
open TerminalContext (Uses close)
open TerminalModelGuard (theory maximal retained)
open TerminalLatticeSample (Calibrated realize)

variable {Γ : List (Fm PTm 1)}

def modelSamples (y : PTm 1) : Prop :=
  let r := (ordinary y).actual cutoff y
  ∀ (M : PRAModel) (x : M.V), M.tm.Holds (r.cofinalGuard r.tailOrder) ![x] →
    Nonempty (Calibrated r.movingInputs (movingOrder r.tailOrder) (theory M x))

theorem scalar_of_point (y : PTm 1) (M : PRAModel) (x : M.V) :
    let r := (ordinary y).actual cutoff y
    let t := movingOrder r.tailOrder
    M.tm.Holds (r.cofinalGuard r.tailOrder) ![x] →
    Nonempty (Calibrated r.movingInputs t (theory M x)) →
    ∃ u : PTm 1, M.tm.Holds (le one u) ![x] ∧
      M.tm.Holds (ScalarElevenCofinal.scalarAtCutoff11 r.movingInputs t u) ![x] := by
  intro r order guard h
  let t := r.tailOrder
  have src := r.cofinal_source t
  have large := r.cofinal_large t
  have max := maximal M x
  have use : Uses (theory M x) [r.cofinalGuard t] := by
    intro φ mem
    rcases List.mem_singleton.mp mem with rfl
    exact guard
  have left := close max use src.andE₁
  have right := close max use src.andE₂
  have bound := close max use large
  obtain ⟨w⟩ := h
  obtain ⟨sample⟩ := realize w max left right bound
  exact sample.local_estimate max left right bound

theorem near_of_model_samples (y : PTm 1) (h : modelSamples y) : nearEstimate y := by
  let r := (ordinary y).actual cutoff y
  let t := r.tailOrder
  have src := r.cofinal_source t
  have large := r.cofinal_large t
  refine TerminalModelScalar.of_model_scalar_term r.movingInputs (movingOrder t) (r.cofinalGuard t)
    (retained r t) src large ?_
  intro M x guard
  exact scalar_of_point y M x guard (h M x guard)

theorem rh_of_model_samples (first : modelSamples cutoff) (second : modelSamples (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_integer_ranges _ _ (integers_of_near _ (near_of_model_samples _ first))
    (integers_of_near _ (near_of_model_samples _ second))

#print axioms scalar_of_point
#print axioms near_of_model_samples
#print axioms rh_of_model_samples

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
