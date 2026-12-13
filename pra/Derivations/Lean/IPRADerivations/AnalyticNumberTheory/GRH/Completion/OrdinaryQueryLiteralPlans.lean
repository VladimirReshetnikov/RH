import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySingletonClocked
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryLiteralBase
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPacketSamples

/-! Use a full-width literal packet on the actual configured sample for each of the two ordinary observations. -/

set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend quoted Exponents entries determinants budget)
open TerminalLatticeSample (OrbitSample fieldInput liveEntries identifies)
open TerminalSourceFamilyTable (familyAt tableSize)
open TerminalModelNumerals (Generated)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open SpreadPacketAction (Levels)
open RHEndpointUnit (cutoff)

variable {Γ : List (Fm PTm 1)}

def literalPlans (y : PTm 1) : Prop :=
  let r := (ordinary y).actual cutoff y
  let s := r.movingInputs
  let t := movingOrder r.tailOrder
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    let Ω := theory M x
    ∃ (p : OrbitSample s t) (L : Levels 1) (A C X word F : PTm 1) (c : ZT 1) (g v : Exponents),
      let w := clocked (literalPlan p L) L p.K A C X c g v
      let b := staged (literalPlan p L) L p.K A C X c g v
      let q := w.reflectedSample L p.K A
      identifies b C Ω ∧ q.tracks word X ∈ Ω ∧ entries q g v ∈ Ω ∧
      (determinants q (quoted b c g v) ∈ Ω ∨ zle (budget q).covolume c ∈ Ω) ∧
      L.valid ∈ Ω ∧ le one p.K ∈ Ω ∧
      le one q.M ∈ Ω ∧ lt q.l (tableSize q.S) ∈ Ω ∧ le one (length (familyAt q.S q.q q.l)) ∈ Ω ∧
      le one q.a.support ∈ Ω ∧ le one F ∈ Ω ∧ le one q.a.group ∈ Ω ∧
      fieldInput q.data q.L q.r ∈ Ω ∧ (∃ i j, liveEntries q.data q.L q.r i j ∈ Ω) ∧
      lt q.i q.a.degree ∈ Ω ∧ remaining q F Ω ∧ costs q F c g v ∈ Ω

theorem packet_of_literal (y : PTm 1) (h : literalPlans y) : packetSamples y := by
  intro M x gen dom
  obtain ⟨p,L,A,C,X,word,F,c,g,v,conj,minor,scalar,det,f,hk,hM,idx,occ,supp,hF,group,
    field,live,label,primes,pay⟩ := h M x gen dom
  exact ⟨literalPlan p L,L,p.K,A,C,X,word,F,c,g,v,conj,minor,scalar,det,
    clocked_plan p L A C X c g v (maximal M x) f hk group supp label (dom.literal_base y),
    hM,idx,occ,supp,hF,group,field,live,label,primes,pay⟩

theorem rh_of_literal_plans (first : literalPlans cutoff)
    (second : literalPlans (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_packet_samples (packet_of_literal _ first) (packet_of_literal _ second)

#print axioms packet_of_literal
#print axioms rh_of_literal_plans

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
