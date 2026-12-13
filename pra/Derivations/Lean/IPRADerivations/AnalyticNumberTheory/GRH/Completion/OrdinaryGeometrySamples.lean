import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryGeometry

/-! Specialize to the available translate count and the ramified dimension. The local ratio and copy bounds are reflexive. -/

set_option autoImplicit false
set_option maxHeartbeats 1860000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item budget chart Tests ready)
open TerminalLatticeSample (OrbitSample identifies)
open NearRowsCofinal (cutoffCoordinate)
open TerminalGainCofinalSource (data)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open TerminalModelNumerals (Generated)
open RHEndpointUnit (cutoff)
open TerminalIndexCofinal (copiesAt)
open SpreadGreedyScalar (translates)

variable {Γ : List (Fm PTm 1)}

def geometrySamples (y : PTm 1) : Prop :=
  let r := (ordinary y).actual cutoff y
  let s := r.movingInputs
  let t := movingOrder r.tailOrder
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    let Ω := theory M x
    ∃ (p : OrbitSample s t) (C X word : PTm 1),
      identifies p C Ω ∧ (ready p C X).tracks word X ∈ Ω ∧
      ∃ u : Tests s t Ω (ready p C X) (fieldPrime s t) (two*p.m) p.m,
        u.τ = translates s cutoffCoordinate t p.M p.a.columns p.m ∧ geometryCheck u ∈ Ω

theorem volume_samples_of_geometry (y : PTm 1) (h : geometrySamples y) : volumeSamples y := by
  intro M x gen dom
  let r := (ordinary y).actual cutoff y
  obtain ⟨p,C,X,word,conj,minor,u,ht,pay⟩ := h M x gen dom
  have self (a : PTm 1) : le a a ∈ theory M x :=
    close (maximal M x) (by simp [Uses] : Uses (theory M x) []) (le_refl _)
  refine ⟨p,C,X,word,two*p.m,p.m,self _,conj,minor,u,?_⟩
  apply volume_of_geometry r r.tailOrder (le_add_left _ _) (dom.ordinary_supply y) u _ pay
  rw [ht]
  exact self _

theorem rh_of_geometry_samples (first : geometrySamples cutoff) (second : geometrySamples (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_volume_samples (volume_samples_of_geometry _ first) (volume_samples_of_geometry _ second)

#print axioms volume_samples_of_geometry
#print axioms rh_of_geometry_samples

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
