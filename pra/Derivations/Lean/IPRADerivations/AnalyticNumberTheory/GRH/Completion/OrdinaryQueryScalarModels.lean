import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryDominantCutoff
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryEventualRows

/-! A scalar estimate at a model-dependent positive scale suffices. Compactness supplies the eventual row at the diagonal query. Its contour can be evaluated again at the doubled cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 1460000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHEndpointUnit (cutoff)
open ScalarElevenCofinal (scalarAtCutoff11)
open TerminalContext (nearRow near_of_scalar)
open TerminalModelGuard (maximal retained)
open TerminalModelHull (hull point generated reflect)
open TerminalModelNumerals (Generated)

def scalarModels (y : PTm 1) : Prop :=
  let r := (ordinary y).actual cutoff y
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    M.tm.Holds (r.cofinalGuard r.tailOrder) ![x] →
    ∃ u : PTm 1, M.tm.Holds (le one u) ![x] ∧
      M.tm.Holds (scalarAtCutoff11 r.movingInputs (movingOrder r.tailOrder) u) ![x]

/-- Compactness only needs the near estimate in the generated submodel.
Any additional variables introduced to obtain it can be local to that model. -/
theorem eventual_of_near_models (y : PTm 1)
    (h : let r := (ordinary y).actual cutoff y
         ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
           r.cofinalGuard r.tailOrder ∈ TerminalModelGuard.theory M x →
           nearRow r.movingInputs (movingOrder r.tailOrder) ∈ TerminalModelGuard.theory M x) :
    ∃ k, eventualNear y k := by
  let r := (ordinary y).actual cutoff y
  let t := r.tailOrder
  let : Inhabited (PTm 1) := ⟨zero⟩
  refine TerminalHenkin.uniform (r.cofinalGuard t) (nearRow r.movingInputs (movingOrder t))
    cutoffCoordinate queryBound directed (retained r t) (.qf (le_QF _ _)) ?_
  intro M x guard high
  have dom : dominates M x := high
  have down := TerminalModelHull.guard M x r t guard
  exact reflect M x (le_QF _ _) (h (hull M x) (point M x) (generated M x) dom.down down)

theorem eventual_of_scalar_models (y : PTm 1) (h : scalarModels y) :
    ∃ k, eventualNear y k := by
  apply eventual_of_near_models
  intro r M x gen dom guard
  let t := r.tailOrder
  exact near_of_scalar r.movingInputs (movingOrder t) (r.cofinalGuard t)
    (r.cofinal_source t) (r.cofinal_large t) (maximal M x) guard (h M x gen dom guard)

#print axioms eventual_of_near_models

theorem rh_of_scalar_models (first : scalarModels cutoff) (second : scalarModels (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_eventual_rows (eventual_of_scalar_models _ first) (eventual_of_scalar_models _ second)

/-- It suffices to prove the scalar comparison for the query at `N`. -/
theorem rh_of_scalar_at_cutoff (h : scalarModels cutoff) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_eventual_at_cutoff (eventual_of_scalar_models cutoff h)

#print axioms rh_of_scalar_at_cutoff
#print axioms eventual_of_scalar_models
#print axioms rh_of_scalar_models

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
