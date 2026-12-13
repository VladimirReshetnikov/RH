import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySingletonOrbit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketBudgetOriginal

/-! An explicit sufficient test on the original packet address program, before multiplication by any selector, projection or covariance matrix. The identity target is the scaled delta and the nonidentity target vanishes. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalLatticeSample (OrbitSample frontReader)
open TerminalLatticeSample.OrbitSample (residueRows)
open NearRowsCofinal (cutoffCoordinate)
open SpreadPacketAction (Levels)
open SpreadPacketBudget (tolerance centered pairing original_zero original_cross cross_excess)
open SpreadPacketProjection (rawCost allowance small)
open SpreadRamifiedBudget (accuracy)
open TerminalContext (Consistent Uses close)

variable {s : PrimeRemainderPairedSourceConfiguration.Inputs} {t : PTm 1} {Ω : Set (Fm PTm 1)}

theorem packet_of_addresses (p : OrbitSample s t) (L : Levels 1) (D A : PTm 1) (F : PTm 2) (x T : PTm 1)
    (max : Maximal Consistent Ω) (f : L.valid ∈ Ω)
    (hd : le one D ∈ Ω) (h : le D p.K ∈ Ω) (hc : le one p.c ∈ Ω) :
    let u := p.reflectedSample L D A
    let b := TerminalJoinNearBound.base s cutoffCoordinate t
    let k := accuracy b*accuracy b
    le (num 9) b ∈ Ω → le p.f b ∈ Ω → le (pw b (num 9)) (succ p.z) ∈ Ω →
    le (two*pw b (num 4)*D*L.count) p.d ∈ Ω → u.omittedEntries D A Ω →
    (∀ i j : PTm 1, lt i p.d ∈ Ω → lt j p.d ∈ Ω →
      small (tolerance b p.d) (centered p.P residueRows frontReader p.K u.R u.inner b i j) ∈ Ω) →
    le one T ∈ Ω → le (ap2 (sumF F) (succ u.j₀) x) (T*succ u.j₀) ∈ Ω →
    (∀ g i j : PTm 1, lt g (succ u.j₀) ∈ Ω → neg (zero ≐ g) ∈ Ω →
      lt i p.d ∈ Ω → lt j p.d ∈ Ω →
      small (rawCost k (allowance (T*u.a.columns) (inst2 F g x)))
        (pairing p.P residueRows frontReader p.K u.R u.inner g i j) ∈ Ω) →
    packetBounds p L D A Ω := by
  intro u b k hb hf hl room tail diag ht mass other
  have key := close max (Γ := []) (by simp [Uses]) u.block_read
  have width := width_mem p max hc
  have size : le one u.a.columns ∈ Ω := close max (Γ := [L.valid,le one D]) (by simp [Uses,f,hd])
    (p.reflected_columns L D A Prf.hyp0 Prf.hyp1)
  have pos : le one b ∈ Ω := close max (Γ := [le (num 9) b]) (by simp [Uses,hb])
    (le_trans (by ipra_pos) Prf.hyp0)
  refine packet_of_scalar p L D A max hb ⟨f,hd,h,hc,hf,hl,tail,?_,room,F,x,T,ht,mass,?_⟩
  · intro i j hi hj
    exact original_zero p.P residueRows frontReader p.K u.R p.d u.inner b i j max key pos width
      hi hj (diag i j hi hj)
  · intro g hg ne
    have scale : le one (T*u.a.columns) ∈ Ω := close max (Γ := [le one T,le one u.a.columns])
      (by simp [Uses,ht,size]) (Common.one_le_mul _ _ Prf.hyp0 Prf.hyp1)
    refine cross_excess u.ambientPacket F u.R p.d u.inner x T b u.a.columns g max width scale ?_
    intro i j hi hj
    exact original_cross p.P residueRows frontReader p.K u.R p.d u.inner g i j _ max key hi hj
      (other g i j hg ne hi hj)

#print axioms packet_of_addresses

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
