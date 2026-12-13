import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySingletonBalanced
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleOrbitLiteralGram

/-! Obtain the full ordinary packet bounds from the programmed constant labels at any equal source and ambient dimensions. No scalar or orbit estimates remain as hypotheses. -/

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
open SpreadRamifiedBudget (accuracy)

theorem packet_of_literals (p : OrbitSample s t) (L : Levels 1) (R : PTm 1)
    (max : Maximal Consistent Ω) (f : L.valid ∈ Ω)
    (hk : le one p.K ∈ Ω) (hg : le one p.a.group ∈ Ω) (hx : le one p.a.support ∈ Ω)
    (hi : lt p.i p.a.degree ∈ Ω) (hc : le one p.c ∈ Ω)
    (w : (p.d ≐ p.K*L.classes) ∈ Ω) :
    let b := TerminalJoinNearBound.base s cutoffCoordinate t
    le (num 9) b ∈ Ω → le p.f b ∈ Ω → le (pw b (num 9)) (succ p.z) ∈ Ω →
    packetBounds (p.literalSeed (accuracy b)) L p.K R Ω := by
  intro b hb hf hl
  have use : Uses Ω [p.d ≐ p.K*L.classes] := by simp [Uses,w]
  have lo := close max use (le_congr Prf.hyp0 (.eqRefl _) (le_refl p.d))
  have up := close max use (le_congr (.eqRefl _) Prf.hyp0 (le_refl p.d))
  refine full_packet (p.literalSeed (accuracy b)) L R max f hk hc lo hb hf hl ?_
  intro j l hj ht
  exact p.literal_error_mem L p.K R b j l max f hk hg hx hi hb hc up hj ht

#print axioms packet_of_literals

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
