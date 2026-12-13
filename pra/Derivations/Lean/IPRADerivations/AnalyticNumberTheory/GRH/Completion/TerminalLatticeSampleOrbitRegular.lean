import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleOrbitKernel

/-! For a regular two-level sample the group action is constructed, and each level is priced only at zero. The Bessel and link estimates refer to that same ambient packet and its computed left division program. -/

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
open SpreadPacketAction (Levels)
open SpreadProjectedOrbit (Links price covariance arithmetic)
open TerminalContext (Consistent)
open GaussianRationalRowElimination (shape)
open GaussianRationalRightMapRank (rightMap)
open SpreadMatrixTrace (same)
open SpreadProjectionPairing (orthogonal)
open SpreadOrthogonalProjector (gram)

variable {Ω : Set (Fm PTm 1)} {s : Inputs} {t : PTm 1} (p : OrbitSample s t)

theorem regular_mem (L : Levels 1) (s₀ : Links 1) (A B : PTm 1)
    (index V : PTm 2) (J H z : PTm 1)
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
    (cov : ∀ g : PTm 1, lt g J ∈ Ω → covariance (p.residue L).ambientPacket index V
      (p.residue L).R p.d (p.residue L).inner z g ∈ Ω)
    (cap : arithmetic (p.residue L).ambientPacket index V (p.residue L).R J H p.d
      (p.residue L).inner (TerminalJoinNearBound.base s cutoffCoordinate t) z ∈ Ω)
    (hp : orthogonal (p.levelKernel L A) (p.residue L).R ∈ Ω)
    (hq : orthogonal (p.levelKernel L B) (p.residue L).R ∈ Ω)
    (both : let M := (p.residue L).R
      same (gram p.Q p.a.columns M) (rightMap (p.levelKernel L A) (p.levelKernel L B) M M M) M M ∈ Ω)
    (a : p.initialShare L A ∈ Ω) (b : p.initialShare L B ∈ Ω)
    (h : price s₀ (p.residue L).ambientPacket residueDiff (succ (pred L.order))
      (p.residue L).R p.d (p.residue L).inner
      (TerminalJoinNearBound.base s cutoffCoordinate t) p.a.columns ∈ Ω) :
    (p.residue L).projectedOrbit (accuracyAt (s := s) (t := t)) ∈ Ω :=
  (p.residue L).bessel_mem s₀ residueDiff residueRecover residueOperator
    (p.levelKernel L A) (p.levelKernel L B) index V J H z max srcF srcG large hv hc hf hl sq iso
    (p.residue_action_mem L max f hv sq iso) hj cov cap hp hq both
    (p.share_mem L A max f hv sq iso hp a) (p.share_mem L B max f hv sq iso hq b) h

#print axioms regular_mem

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.OrbitSample
