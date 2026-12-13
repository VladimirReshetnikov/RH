import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySingletonGram
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleOrbitDomination

/-! At balanced width the single raw Gram test proves both the subgroup moment and the full price. When every class slot is retained the omitted-entry tests disappear as well. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalLatticeSample (OrbitSample)
open NearRowsCofinal (cutoffCoordinate)
open SpreadPacketAction (Levels)
open SpreadPacketBudget (stay links room balanced unit_test)
open TerminalContext (Consistent Uses close)

variable {s : PrimeRemainderPairedSourceConfiguration.Inputs} {t : PTm 1} {Ω : Set (Fm PTm 1)}

theorem packet_of_peak (p : OrbitSample s t) (L : Levels 1) (D A : PTm 1)
    (max : Maximal Consistent Ω) (f : L.valid ∈ Ω)
    (hd : le one D ∈ Ω) (h : le D p.K ∈ Ω) (hc : le one p.c ∈ Ω) :
    let u := p.reflectedSample L D A
    let b := TerminalJoinNearBound.base s cutoffCoordinate t
    le (num 9) b ∈ Ω → le p.f b ∈ Ω → le (pw b (num 9)) (succ p.z) ∈ Ω →
    room (D*L.classes) p.d b ∈ Ω → u.omittedEntries D A Ω → gramTests u Ω →
    packetBounds p L D A Ω := by
  intro u b hb hf hl w tail test
  let r := p.reflected L D A
  have e := unit_test u.ambientPacket u.R u.d u.inner b max hb (width_mem p max hc) test
  exact ⟨f,hd,h,hc,hf,hl,tail,links u.ambientPacket b,zero,stay,stay,one,zero,
    close max (Γ := []) (by simp [Uses]) (le_refl one),
    fun g _ => r.singleton_mem L g max f,raw_of_gram p L D A max f hd h hc test,
    p.dominated_price_mem L D A b max f hd h hc hb w e⟩

theorem no_tail (p : OrbitSample s t) (A : PTm 1) (max : Maximal Consistent Ω) :
    p.omittedEntries p.K A Ω := by
  intro c j i _hc hj _hi
  exfalso
  apply max.1 (Δ := [lt j (monus p.K p.K)]) (by simp [Uses,hj])
  exact lt_irrefl zero _ (lt_of_le_of_lt (zero_le j)
    (lt_congr (.eqRefl _) (monus_self p.K) Prf.hyp0))

theorem full_packet (p : OrbitSample s t) (L : Levels 1) (A : PTm 1)
    (max : Maximal Consistent Ω) (f : L.valid ∈ Ω)
    (hk : le one p.K ∈ Ω) (hc : le one p.c ∈ Ω) (w : le (p.K*L.classes) p.d ∈ Ω) :
    let b := TerminalJoinNearBound.base s cutoffCoordinate t
    le (num 9) b ∈ Ω → le p.f b ∈ Ω → le (pw b (num 9)) (succ p.z) ∈ Ω →
    gramTests (p.reflectedSample L p.K A) Ω → packetBounds p L p.K A Ω := by
  intro b hb hf hl test
  have paid := close max (Γ := [le (num 9) b,le (p.K*L.classes) p.d]) (by simp [Uses,hb,w])
    (balanced _ _ b (le_trans (by ipra_pos) Prf.hyp0) Prf.hyp1)
  exact packet_of_peak p L p.K A max f hk
    (close max (Γ := []) (by simp [Uses]) (le_refl p.K)) hc hb hf hl paid
    (no_tail (p.reflectedSample L p.K A) A max) test

#print axioms packet_of_peak
#print axioms no_tail
#print axioms full_packet

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
