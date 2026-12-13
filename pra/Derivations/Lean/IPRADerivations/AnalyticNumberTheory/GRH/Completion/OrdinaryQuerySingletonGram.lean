import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryRawOrbit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleOrbitSingleton
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketBudgetEntries

/-! At the singleton the signed raw tests reduce to the ordinary source Gram errors of the untranslated packet. The pair of source coordinates ranges independently over the full source dimension. -/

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
open SpreadPacketProjection (small rawCost allowance)
open SpreadProjectedOrbit (sixth)

variable {s : PrimeRemainderPairedSourceConfiguration.Inputs} {t : PTm 1} {Ω : Set (Fm PTm 1)}

def gramTests (p : OrbitSample s t) (Ω : Set (Fm PTm 1)) :=
  let b := TerminalJoinNearBound.base s cutoffCoordinate t
  let k := accuracy b*accuracy b
  let a := rawCost k (allowance ((sixth b*sixth b)*((one+zero)*(p.d*p.d))) (one*p.d))
  ∀ i j : PTm 1, lt i p.d ∈ Ω → lt j p.d ∈ Ω →
    small a (SpreadPacketBudget.error p.ambientPacket p.R p.d p.inner k i j) ∈ Ω

theorem width_mem (p : OrbitSample s t) (max : Maximal Consistent Ω) (hc : le one p.c ∈ Ω) :
    le one p.d ∈ Ω :=
  close max (Γ := [le one p.c]) (by simp [Uses,hc])
    (Common.one_le_mul _ _ Prf.hyp0 (pw_one_le (Common.one_le_succ p.z) p.f))

theorem raw_of_gram (p : OrbitSample s t) (L : Levels 1) (D A : PTm 1)
    (max : Maximal Consistent Ω) (f : L.valid ∈ Ω)
    (hd : le one D ∈ Ω) (h : le D p.K ∈ Ω) (hc : le one p.c ∈ Ω)
    (e : gramTests (p.reflectedSample L D A) Ω) :
    raw (p.reflected L D A) L zero stay one zero Ω := by
  intro g i _hg hi
  let u := p.reflectedSample L D A
  exact SpreadPacketBudget.entry_mem u.ambientPacket u.R u.d u.inner _ g i _ max
    (width_mem p max hc) hi (p.singleton_covariance L D A g max f hd h) e

#print axioms width_mem
#print axioms raw_of_gram

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
