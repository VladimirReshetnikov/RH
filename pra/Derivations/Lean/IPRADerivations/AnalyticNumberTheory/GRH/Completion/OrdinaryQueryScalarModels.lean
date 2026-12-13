import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryCofinalSamples

/-! A scalar estimate at a model-dependent positive scale suffices. Compactness on generated hulls supplies the two eventual rows without a uniform choice of height data. -/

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
open ScalarElevenCofinal (scalarAtCutoff11 near_bound_of_scalar11)
open TerminalContext (Uses close nearRow)
open TerminalModelGuard (theory maximal retained)
open TerminalModelHull (hull point generated reflect)
open TerminalModelNumerals (Generated)

variable {Γ : List (Fm PTm 1)}

def scalarModels (y : PTm 1) : Prop :=
  let r := (ordinary y).actual cutoff y
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    M.tm.Holds (r.cofinalGuard r.tailOrder) ![x] →
    ∃ u : PTm 1, M.tm.Holds (le one u) ![x] ∧
      M.tm.Holds (scalarAtCutoff11 r.movingInputs (movingOrder r.tailOrder) u) ![x]

theorem eventual_of_scalar_models (y : PTm 1) (h : scalarModels y) :
    ∃ k, eventualNear y k := by
  let r := (ordinary y).actual cutoff y
  let t := r.tailOrder
  letI : Inhabited (PTm 1) := ⟨zero⟩
  refine TerminalHenkin.uniform (r.cofinalGuard t) (nearRow r.movingInputs (movingOrder t))
    cutoffCoordinate queryBound directed (retained r t) (.qf (le_QF _ _)) ?_
  intro M x guard high
  have dom : dominates M x := high
  let a := movingOrder t
  let G := r.cofinalGuard t
  have down := TerminalModelHull.guard M x r t guard
  obtain ⟨u,pos,estimate⟩ := h (hull M x) (point M x) (generated M x) dom.down down
  have src := r.cofinal_source t
  have prf := near_bound_of_scalar11 r.movingInputs cutoffCoordinate a u
    (Γ := [le one u,scalarAtCutoff11 r.movingInputs a u,G])
    src.andE₁.wk.wk src.andE₂.wk.wk (r.cofinal_large t).wk.wk Prf.hyp0 Prf.hyp1
  exact reflect M x (le_QF _ _) ((hull M x).sound prf ![point M x] (by
    intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl <;> assumption))

theorem rh_of_scalar_models (first : scalarModels cutoff) (second : scalarModels (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_eventual_rows (eventual_of_scalar_models _ first) (eventual_of_scalar_models _ second)

#print axioms eventual_of_scalar_models
#print axioms rh_of_scalar_models

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
