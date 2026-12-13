import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryProjectedTests

/-! A model-dependent reflected sample suffices at each of the two ordinary queries. The reflection pays all projection tests and the residual prime choices pay the assigned-row probes. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item row Tests quoted Exponents)
open TerminalLatticeSample (OrbitSample localCheck fieldInput liveEntries)
open TerminalSourceFamilyTable (familyAt tableSize)
open TerminalModelNumerals (Generated)
open NearRowsCofinal (cutoffCoordinate)
open TerminalGainCofinalSource (data)
open SpreadGreedyScalar (translates)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open TerminalPrimeRecurrence (choices)
open GaussianRationalRowElimination (shape)
open SpreadInducedAction (coisometry identity_at)
open SpreadPacketAction (Levels)
open TerminalLatticeSample (identifies)
open TerminalRateAccount (entries determinants budget)
open RHEndpointUnit (cutoff)

variable {Γ : List (Fm PTm 1)}

def reflectedSamples (y : PTm 1) : Prop :=
  let r := (ordinary y).actual cutoff y
  let s := r.movingInputs
  let t := movingOrder r.tailOrder
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    let Ω := theory M x
    ∃ (p : OrbitSample s t) (L : Levels 1) (D A C X word H F : PTm 1) (c : ZT 1) (g v : Exponents),
      let b := p.reflectedSample L D A
      let a := quoted b c g v
      let q := (a.install b).configure C X
      le one D ∈ Ω ∧ le D p.K ∈ Ω ∧ identifies b C Ω ∧ q.tracks word X ∈ Ω ∧
      entries q g v ∈ Ω ∧ (determinants q a ∈ Ω ∨ zle (budget q).covolume c ∈ Ω) ∧
      Screen q H F Ω ∧ costs q F c g v ∈ Ω

theorem local_of_reflected (y : PTm 1) (h : reflectedSamples y) : localSamples y := by
  intro M x gen dom
  obtain ⟨p,L,D,A,C,X,word,H,F,c,g,v,hd,fit,conj,minor,scalars,det,tests,pay⟩ := h M x gen dom
  have sq := reflected_projection p L D A C X c g v hd fit
  exact ⟨p.reflectedSample L D A,C,X,word,c,g,v,conj,minor,scalars,det,
    dom.projected_tests gen y _ H F c g v sq tests pay⟩

theorem rh_of_reflected_samples (first : reflectedSamples cutoff)
    (second : reflectedSamples (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_local_samples (local_of_reflected _ first) (local_of_reflected _ second)

#print axioms local_of_reflected
#print axioms rh_of_reflected_samples

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
