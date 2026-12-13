import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleOrbitAddresses

/-! In the permutation case the source checks are seed address comparisons and one undilated second moment with its block formula. Each level kernel needs only the discarded energy at zero. -/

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
open SpreadPacketAction (Levels sourceOperator)
open SpreadProjectedOrbit (Links price)
open TerminalContext (Consistent)
open GaussianRationalRowElimination (shape)
open GaussianRationalRightMapRank (rightMap)
open SpreadMatrixTrace (same)
open SpreadProjectionPairing (orthogonal)
open SpreadOrthogonalProjector (gram)

variable {Ω : Set (Fm PTm 1)} {s : Inputs} {t : PTm 1} (p : OrbitSample s t)

theorem unfolded_mem (L : Levels 1) (s₀ : Links 1) (A B : PTm 1)
    (index v w : PTm 2) (J H E : PTm 1)
    (max : Maximal Consistent Ω)
    (srcF : source s.leftModulus s.twist ∈ Ω) (srcG : source s.rightModulus s.twist ∈ Ω)
    (large : le (cutoffWithPlaces s t) cutoffCoordinate ∈ Ω)
    (f : L.valid ∈ Ω)
    (hv : le one p.a.columns ∈ Ω) (hc : le one p.c ∈ Ω)
    (hf : le p.f (TerminalJoinNearBound.base s cutoffCoordinate t) ∈ Ω)
    (hl : le (pw (TerminalJoinNearBound.base s cutoffCoordinate t) (num 9)) (succ p.z) ∈ Ω)
    (sq : shape p.Q p.a.columns (p.residue L).R ∈ Ω)
    (iso : coisometry p.Q p.a.columns (p.residue L).R ∈ Ω)
    (hj : le one J ∈ Ω)
    (addr : ∀ g : PTm 1, lt g J ∈ Ω → p.addressTest L index v w g ∈ Ω)
    (blk : p.blockFormula L index v E J H (TerminalJoinNearBound.base s cutoffCoordinate t) ∈ Ω)
    (err : SpreadProjectedOrbit.unscaled E J H p.d (TerminalJoinNearBound.base s cutoffCoordinate t) ∈ Ω)
    (hp : orthogonal (p.levelKernel L A) (p.residue L).R ∈ Ω)
    (hq : orthogonal (p.levelKernel L B) (p.residue L).R ∈ Ω)
    (both : let M := (p.residue L).R
      same (gram p.Q p.a.columns M) (rightMap (p.levelKernel L A) (p.levelKernel L B) M M M) M M ∈ Ω)
    (a : p.initialShare L A ∈ Ω) (b : p.initialShare L B ∈ Ω)
    (h : price s₀ (p.residue L).ambientPacket residueDiff (succ (pred L.order))
      (p.residue L).R p.d (p.residue L).inner
      (TerminalJoinNearBound.base s cutoffCoordinate t) p.a.columns ∈ Ω) :
    (p.residue L).projectedOrbit (accuracyAt (s := s) (t := t)) ∈ Ω :=
  p.regular_mem L s₀ A B index (sourceOperator v) J H (p.sourceKey L)
    max srcF srcG large f hv hc hf hl sq iso hj
    (fun g hg => p.address_covariance_mem L index v w g max f hv sq iso (addr g hg))
    (p.expansion_mem L index v E J H _ max blk err) hp hq both a b h

#print axioms unfolded_mem

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.OrbitSample
