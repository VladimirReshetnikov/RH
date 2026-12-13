import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySingletonDeviation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleOrbitPrices

/-! The scalar source Gram bounds pay for the identity. The other correlations and omitted entries are tested on the actual reflected packet. This produces all the witnesses in the ordinary query, including the source maps and link tables. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalLatticeSample (OrbitSample)
open NearRowsCofinal (cutoffCoordinate)
open SpreadPacketAction (Levels sourceOperator)
open SpreadPacketBudget (stay)
open SpreadRamifiedBudget (accuracy)
open TerminalContext (Consistent Uses close)
open SpreadPacketBudget (links)

variable {s : PrimeRemainderPairedSourceConfiguration.Inputs} {t : PTm 1} {Ω : Set (Fm PTm 1)}

def scalarBounds (p : OrbitSample s t) (L : Levels 1) (D A : PTm 1) (Ω : Set (Fm PTm 1)) :=
  let u := p.reflectedSample L D A
  let b := TerminalJoinNearBound.base s cutoffCoordinate t
  L.valid ∈ Ω ∧ le one D ∈ Ω ∧ le D p.K ∈ Ω ∧ le one p.c ∈ Ω ∧ le p.f b ∈ Ω ∧
    le (pw b (num 9)) (succ p.z) ∈ Ω ∧ u.omittedEntries D A Ω ∧ gramTests u Ω ∧
    le (two*pw b (num 4)*D*L.count) p.d ∈ Ω ∧ ∃ F x T, u.correlations F x T b Ω

theorem packet_of_scalar (p : OrbitSample s t) (L : Levels 1) (D A : PTm 1)
    (max : Maximal Consistent Ω)
    (hb : le (num 9) (TerminalJoinNearBound.base s cutoffCoordinate t) ∈ Ω)
    (tests : scalarBounds p L D A Ω) :
    packetBounds p L D A Ω := by
  obtain ⟨f,hd,h,hc,hf,hl,tail,gram,room,F,x,T,corr⟩ := tests
  let r := p.reflected L D A
  let u := p.reflectedSample L D A
  let b := TerminalJoinNearBound.base s cutoffCoordinate t
  have err := raw_of_gram p L D A max f hd h hc gram
  have dev := singleton_deviation p L D A max f hd h hc err hb
  exact ⟨f,hd,h,hc,hf,hl,tail,links u.ambientPacket b,zero,stay,stay,one,zero,
    close max (Γ := []) (by simp [Uses]) (le_refl one),
    fun g _ => r.singleton_mem L g max f,err,p.reflected_price_mem L D A b F x T max f hc hb room dev corr⟩

#print axioms packet_of_scalar

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
