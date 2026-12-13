import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryLocalCosts

/-! It suffices to check the covolume and signed volume estimates, and the filling bit bound with the two assigned scalar rows on the same sample at either query. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item Prices Tests)
open TerminalLatticeSample (OrbitSample identifies)
open NearRowsCofinal (cutoffCoordinate)
open TerminalGainCofinalSource (data)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open TerminalModelNumerals (Generated)
open RHEndpointUnit (cutoff)
open TerminalIndexCofinal (copiesAt)
open SpreadGreedyScalar (translates)
open TerminalRateAccount (quoted entries determinants Exponents budget unitCost)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)

variable {Γ : List (Fm PTm 1)}

def localSamples (y : PTm 1) : Prop :=
  let r := (ordinary y).actual cutoff y
  let s := r.movingInputs
  let t := movingOrder r.tailOrder
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    let Ω := theory M x
    ∃ (p : OrbitSample s t) (C X word : PTm 1) (c : ZT 1) (g v : Exponents),
      let a := quoted p c g v
      let q := (a.install p).configure C X
      identifies p C Ω ∧ q.tracks word X ∈ Ω ∧ entries q g v ∈ Ω ∧
      (determinants q a ∈ Ω ∨ zle (budget q).covolume c ∈ Ω) ∧
      ∃ u : Tests s t Ω q (fieldPrime s t) (two*p.m) p.m,
        u.τ = translates s cutoffCoordinate t p.M p.a.columns p.m ∧
        assignedRows u ∧ localCosts u c g v ∈ Ω

theorem coefficients_of_local (y : PTm 1) (h : localSamples y) : coefficientSamples y := by
  intro M x gen dom
  let r := (ordinary y).actual cutoff y
  let s := r.movingInputs
  let t := movingOrder r.tailOrder
  obtain ⟨p,C,X,word,c,g,v,conj,minor,fit,det,u,ht,rows,pay⟩ := h M x gen dom
  exact ⟨p,C,X,word,c,g,v,conj,minor,fit,det,u,ht,
    costs_of_local r r.tailOrder (le_add_left _ _) (dom.ordinary_supply y) u rows c g v pay⟩

theorem rh_of_local_samples (first : localSamples cutoff) (second : localSamples (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_coefficient_samples (coefficients_of_local _ first) (coefficients_of_local _ second)

#print axioms coefficients_of_local
#print axioms rh_of_local_samples

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
