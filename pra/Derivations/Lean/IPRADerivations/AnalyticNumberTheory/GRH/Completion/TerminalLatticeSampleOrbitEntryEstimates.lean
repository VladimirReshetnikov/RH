import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleOrbitTail
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleOrbitAddresses
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketProjectionMomentEntries

/-! For the permutation source model both costs are now scalar tests. The actual omitted entries and the signed errors of the unfolded packet are tested at arbitrary term indices. No comparison is required on any retained slot. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.OrbitSample

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadPacketAction (Levels sourceOperator)
open SpreadPacketProjection (momentEntries moment_estimate entryTests tail_of_entries)
open SpreadProjectedOrbit (Links price)
open TerminalContext (Consistent Uses close)

variable {Ω : Set (Fm PTm 1)} {s : Inputs} {t : PTm 1} (p : OrbitSample s t)

def omittedEntries (D A : PTm 1) (Ω : Set (Fm PTm 1)) :=
  entryTests (p.rotated A) D p.K p.a.classes p.d
    (SpreadPacketProjection.allowance (p.a.classes*monus p.K D) SpreadLevelScale.discarded) Ω

theorem entries_mem (L : Levels 1) (D A : PTm 1) (s₀ : Links 1)
    (index v w : PTm 2) (J H E : PTm 1)
    (max : Maximal Consistent Ω)
    (srcF : source s.leftModulus s.twist ∈ Ω) (srcG : source s.rightModulus s.twist ∈ Ω)
    (large : le (cutoffWithPlaces s t) cutoffCoordinate ∈ Ω)
    (f : L.valid ∈ Ω) (hd : le one D ∈ Ω) (h : le D p.K ∈ Ω)
    (hc : le one p.c ∈ Ω)
    (hf : le p.f (TerminalJoinNearBound.base s cutoffCoordinate t) ∈ Ω)
    (hl : le (pw (TerminalJoinNearBound.base s cutoffCoordinate t) (num 9)) (succ p.z) ∈ Ω)
    (hj : le one J ∈ Ω) :
    let u := p.reflectedSample L D A
    let b := TerminalJoinNearBound.base s cutoffCoordinate t
    (∀ g : PTm 1, lt g J ∈ Ω → (p.reflected L D A).addressTest L index v w g ∈ Ω) →
    (p.reflected L D A).blockFormula L index v E J H b ∈ Ω →
    momentEntries E J H p.d b Ω →
    u.omittedEntries D A Ω →
    price s₀ u.ambientPacket residueDiff (succ u.j₀) u.R u.d u.inner b u.a.columns ∈ Ω →
    u.projectedOrbit (accuracyAt (s := s) (t := t)) ∈ Ω := by
  intro u b addr blk err rows links
  let r := p.reflected L D A
  let Δ := [L.valid,le one D,le D p.K]
  have get (i : Fin Δ.length) : Δ ⊢[PRAAx] Δ.get i := .hyp (List.get_mem _ _)
  have ok : Uses Ω Δ := by simp [Δ,Uses,f,hd,h]
  have hv := close max ok (p.reflected_columns L D A (get 0) (get 1))
  have sq := close max ok (p.reflected_shape L D A)
  have iso := close max ok (p.reflected_rows L D A (get 1) (get 2))
  have cost := moment_estimate E J H p.d b max err
  have tail := tail_of_entries (u.rotated A) D u.K u.a.classes u.d SpreadLevelScale.discarded max h rows
  exact p.reflected_mem L D A u.initialCoordinates s₀ index (sourceOperator v) J H (r.sourceKey L)
    max srcF srcG large f hd h hc hf hl hj
    (fun g hg => r.address_covariance_mem L index v w g max f hv sq iso (addr g hg))
    (r.expansion_mem L index v E J H b max blk cost)
    (p.reconstruct_tail_mem L D A max hd h tail) links

#print axioms entries_mem

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.OrbitSample
