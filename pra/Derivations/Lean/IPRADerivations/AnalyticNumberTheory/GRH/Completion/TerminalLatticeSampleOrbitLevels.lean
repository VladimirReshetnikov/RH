import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleOrbitLinks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectedOrbitLevels

/-! On the original packet program the two discarded energies may be estimated separately at every term index. The links are tested at the computed maximal fixer; no retained action is required. -/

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
open SpreadInducedAction (coisometry)
open SpreadGreedyStack (fields)
open SpreadRamifiedBudget (accuracy)
open SpreadProjectedOrbit (Links price)
open TerminalContext (Consistent Uses close and_mem)

variable {Γ : List (Fm PTm 1)} {s : Inputs} {t : PTm 1} (p : OrbitSample s t)

open GaussianRationalRowElimination (shape)
open GaussianRationalRightMapRank (rightMap)
open SpreadTranslatedUnitary (action)
open SpreadTranslatedTable (translate)
open SpreadLinkYoung (deviation_test)
open SpreadMatrixTrace (same)
open SpreadProjectionPairing (orthogonal)
open SpreadOrthogonalProjector (gram)
open SpreadGramError (removed)
open SpreadLevelScale (share)

variable {Ω : Set (Fm PTm 1)}

theorem links_mem (s₀ : Links 1) (perm inv U : PTm 2)
    (max : Maximal Consistent Ω)
    (srcF : source s.leftModulus s.twist ∈ Ω) (srcG : source s.rightModulus s.twist ∈ Ω)
    (large : le (cutoffWithPlaces s t) cutoffCoordinate ∈ Ω)
    (e : p.linkTests s₀ perm inv U ∈ Ω) :
    p.projectedOrbit (accuracyAt (s := s) (t := t)) ∈ Ω := by
  let Δ := [source s.leftModulus s.twist,source s.rightModulus s.twist,
    le (cutoffWithPlaces s t) cutoffCoordinate,p.linkTests s₀ perm inv U]
  have get (i : Fin Δ.length) : Δ ⊢[PRAAx] Δ.get i := .hyp (List.get_mem _ _)
  exact close max (Γ := Δ) (by simp [Δ,Uses,srcF,srcG,large,e])
    (p.orbit_of_links s₀ perm inv U (get 0) (get 1) (get 2) (get 3))

def levelShare (P : PTm 1) (Ω : Set (Fm PTm 1)) :=
  ∀ g : PTm 1, lt g (succ p.j₀) ∈ Ω →
    share (removed P (translate p.ambientPacket p.R p.d g p.inner) p.R p.d) p.R p.d ∈ Ω

theorem levels_mem (s₀ : Links 1) (perm inv U : PTm 2) (P Q : PTm 1)
    (max : Maximal Consistent Ω)
    (srcF : source s.leftModulus s.twist ∈ Ω) (srcG : source s.rightModulus s.twist ∈ Ω)
    (large : le (cutoffWithPlaces s t) cutoffCoordinate ∈ Ω)
    (hv : le one p.a.columns ∈ Ω) (hc : le one p.c ∈ Ω)
    (hf : le p.f (TerminalJoinNearBound.base s cutoffCoordinate t) ∈ Ω)
    (hl : le (pw (TerminalJoinNearBound.base s cutoffCoordinate t) (num 9)) (succ p.z) ∈ Ω)
    (sq : shape p.Q p.a.columns p.R ∈ Ω) (iso : coisometry p.Q p.a.columns p.R ∈ Ω)
    (act : action p.ambientPacket perm inv U (succ p.j₀) p.R p.d p.inner ∈ Ω)
    (dev : deviation_test p.ambientPacket p.R p.d p.inner (TerminalJoinNearBound.base s cutoffCoordinate t) ∈ Ω)
    (hp : orthogonal P p.R ∈ Ω) (hq : orthogonal Q p.R ∈ Ω)
    (both : same (gram p.Q p.a.columns p.R) (rightMap P Q p.R p.R p.R) p.R p.R ∈ Ω)
    (a : p.levelShare P Ω) (b : p.levelShare Q Ω)
    (h : price s₀ p.ambientPacket perm (succ p.j₀) p.R p.d p.inner
      (TerminalJoinNearBound.base s cutoffCoordinate t) p.a.columns ∈ Ω) :
    p.projectedOrbit (accuracyAt (s := s) (t := t)) ∈ Ω := by
  have drop := SpreadProjectedOrbit.discarded_of_shares p.ambientPacket P Q p.Q (succ p.j₀)
    p.a.columns p.R p.d p.inner max hp hq iso both a b
  apply p.links_mem s₀ perm inv U max srcF srcG large
  exact and_mem max hv <| and_mem max hc <| and_mem max hf <| and_mem max hl <|
    and_mem max sq <| and_mem max iso <| and_mem max act <| and_mem max dev <| and_mem max drop h

#print axioms links_mem
#print axioms levels_mem

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.OrbitSample
