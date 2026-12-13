import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryReflectionOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryRawOrbit

/-! Use the same final packet in the raw estimates, determinant, scalar prices and local probes. The calculation of the reflected matrix can be delayed until after the final precision is known. -/

set_option autoImplicit false
set_option maxHeartbeats 2450000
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

def packetSamples (y : PTm 1) : Prop :=
  let r := (ordinary y).actual cutoff y
  let s := r.movingInputs
  let t := movingOrder r.tailOrder
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    let Ω := theory M x
    ∃ (p : OrbitSample s t) (L : Levels 1) (D A C X word F : PTm 1) (c : ZT 1) (g v : Exponents),
      let w := clocked p L D A C X c g v
      let b := staged p L D A C X c g v
      let q := w.reflectedSample L D A
      identifies b C Ω ∧ q.tracks word X ∈ Ω ∧ entries q g v ∈ Ω ∧
      (determinants q (quoted b c g v) ∈ Ω ∨ zle (budget q).covolume c ∈ Ω) ∧
      packetBounds w L D A Ω ∧
      le one q.M ∈ Ω ∧ lt q.l (tableSize q.S) ∈ Ω ∧ le one (length (familyAt q.S q.q q.l)) ∈ Ω ∧
      le one q.a.support ∈ Ω ∧ le one F ∈ Ω ∧ le one q.a.group ∈ Ω ∧
      fieldInput q.data q.L q.r ∈ Ω ∧ (∃ i j, liveEntries q.data q.L q.r i j ∈ Ω) ∧
      lt q.i q.a.degree ∈ Ω ∧ remaining q F Ω ∧ costs q F c g v ∈ Ω

theorem local_of_packet (y : PTm 1) (h : packetSamples y) : localSamples y := by
  intro M x gen dom
  obtain ⟨p,L,D,A,C,X,word,F,c,g,v,conj,minor,scalar,det,est,hM,idx,occ,supp,hF,group,
    field,live,label,primes,pay⟩ := h M x gen dom
  let w := clocked p L D A C X c g v
  let b := staged p L D A C X c g v
  let q := w.reflectedSample L D A
  have orbit := dom.raw_orbit y w L D A est
  have sq := staged_projection p L D A C X c g v est.2.1 est.2.2.1
  have account := dom.projected_tests gen y q _ F c g v sq
    ⟨hM,orbit,idx,occ,supp,hF,group,field,live,label,primes⟩ pay
  have eq : ((quoted b c g v).install b).configure C X = q := staged_eq p L D A C X c g v
  refine ⟨b,C,X,word,c,g,v,conj,?_⟩
  rw [eq]
  exact ⟨minor,scalar,det,account⟩

theorem rh_of_packet_samples (first : packetSamples cutoff)
    (second : packetSamples (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_local_samples (local_of_packet _ first) (local_of_packet _ second)

#print axioms local_of_packet
#print axioms rh_of_packet_samples

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
