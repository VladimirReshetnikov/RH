import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryRawMoment

/-! For each ordinary query use its supply guard, the exact discrepancy and the raw entry bounds to pay the projected orbit requirement of the reflected sample. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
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
open TerminalLatticeSample.OrbitSample (accuracyAt residueDiff nine)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open SpreadRamifiedBudget (accuracy)
open SpreadProjectedOrbit (Links amplitudes principal packet price sixth)
open SpreadPacketProjection (rawCost rawDifference small allowance raw_moment)
open SpreadPacketAction (sourceOperator)

variable {Γ : List (Fm PTm 1)}

variable {s : PrimeRemainderPairedSourceConfiguration.Inputs} {t : PTm 1} {M : PRAModel} {x : M.V}

def packetBounds (p : OrbitSample s t) (L : Levels 1) (D A : PTm 1) (Ω : Set (Fm PTm 1)) :=
  let r := p.reflected L D A
  let u := p.reflectedSample L D A
  let b := TerminalJoinNearBound.base s cutoffCoordinate t
  L.valid ∈ Ω ∧ le one D ∈ Ω ∧ le D p.K ∈ Ω ∧ le one p.c ∈ Ω ∧ le p.f b ∈ Ω ∧
  le (pw b (num 9)) (succ p.z) ∈ Ω ∧ u.omittedEntries D A Ω ∧
  ∃ (links : Links 1) (index v w : PTm 2) (J H : PTm 1),
    le one J ∈ Ω ∧
    (∀ g : PTm 1, lt g J ∈ Ω → r.addressTest L index v w g ∈ Ω) ∧
    raw r L index v J H Ω ∧
    price links u.ambientPacket residueDiff (succ u.j₀) u.R u.d u.inner b u.a.columns ∈ Ω

theorem dominates.raw_orbit (dom : dominates M x) (y : PTm 1) :
    let r := (ordinary y).actual RHEndpointUnit.cutoff y
    let s := r.movingInputs
    let t := movingOrder r.tailOrder
    ∀ (p : OrbitSample s t) (L : Levels 1) (D A : PTm 1),
      packetBounds p L D A (theory M x) →
      (p.reflectedSample L D A).projectedOrbit (accuracyAt (s := s) (t := t)) ∈ theory M x := by
  intro r s t p L D A tests
  obtain ⟨f,hd,h,hc,hf,hl,tail,links,index,v,w,J,H,hj,addr,err,pr⟩ := tests
  have use := prepend (dom.ordinary_supply y) (by simp [Uses] : Uses (theory M x) [])
  have src := close (maximal M x) use (r.supply_sources r.tailOrder)
  have large : le (cutoffWithPlaces s t) cutoffCoordinate ∈ theory M x :=
    close (maximal M x) use (item use 0).andE₁.andE₂
  let a := p.reflected L D A
  let b := TerminalJoinNearBound.base s cutoffCoordinate t
  exact p.entries_mem L D A links index v w J H (a.discrepancy L index v J H b)
    (maximal M x) src.1 src.2 large f hd h hc hf hl hj addr
    (a.discrepancy_mem L index v J H (maximal M x) src.1 src.2 large)
    (moment_of_raw a L index v J H src.1 src.2 large err) tail pr

#print axioms dominates.raw_orbit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
