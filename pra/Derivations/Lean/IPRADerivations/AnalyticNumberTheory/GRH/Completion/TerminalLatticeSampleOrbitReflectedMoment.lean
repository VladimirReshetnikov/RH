import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleOrbitReflectedLinks

/-! The reflected packet meets the orbit requirement once the source moment, one reconstruction and the link price are paid. The column count, layout, coisometry, actions and all other translates come from the sample. -/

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
open SpreadPacketAction (Levels)
open SpreadProjectedOrbit (Links price covariance arithmetic identity_mem)
open SpreadLinkYoung (deviation_test)
open TerminalContext (Consistent Uses close)

variable {Ω : Set (Fm PTm 1)} {s : Inputs} {t : PTm 1} (p : OrbitSample s t)

theorem reflected_mem (L : Levels 1) (D A W : PTm 1) (s₀ : Links 1)
    (index V : PTm 2) (J H z : PTm 1)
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
    (∀ g : PTm 1, lt g J ∈ Ω → covariance u.ambientPacket index V u.R u.d u.inner z g ∈ Ω) →
    arithmetic u.ambientPacket index V u.R J H u.d u.inner b z ∈ Ω →
    u.reconstruction W ∈ Ω →
    price s₀ u.ambientPacket residueDiff (succ u.j₀) u.R u.d u.inner b u.a.columns ∈ Ω →
    u.projectedOrbit (accuracyAt (s := s) (t := t)) ∈ Ω := by
  intro u b cov cap e links
  let Ξ := [source s.leftModulus s.twist,source s.rightModulus s.twist,
    le (cutoffWithPlaces s t) cutoffCoordinate,le one p.c]
  have read (i : Fin Ξ.length) : Ξ ⊢[PRAAx] Ξ.get i := .hyp (List.get_mem _ _)
  have use : Uses Ω Ξ := by simp [Ξ,Uses,srcF,srcG,large,hc]
  have hn := close max use (nine (s := s) (t := t) (read 0) (read 1) (read 2))
  have d : le one u.d ∈ Ω :=
    close max use (Common.one_le_mul _ _ (read 3) (pw_one_le (Common.one_le_succ p.z) p.f))
  have dev := identity_mem u.ambientPacket index V u.R J H u.d u.inner b z max d hj hn cov cap
  let Δ := [L.valid,le one D,le D p.K,le one p.c,le p.f b,le (pw b (num 9)) (succ p.z),
    deviation_test u.ambientPacket u.R u.d u.inner b,u.reconstruction W,
    price s₀ u.ambientPacket residueDiff (succ u.j₀) u.R u.d u.inner b u.a.columns]
  have get (i : Fin Δ.length) : Δ ⊢[PRAAx] Δ.get i := .hyp (List.get_mem _ _)
  change le p.f b ∈ Ω at hf
  change le (pw b (num 9)) (succ p.z) ∈ Ω at hl
  have ok : Uses Ω Δ := by simp [Δ,Uses,f,hd,h,hc,hf,hl,dev,e,links]
  exact u.links_mem s₀ residueDiff residueRecover residueOperator max srcF srcG large
    (close max ok (p.reflected_links L D A W s₀
      (get 0) (get 1) (get 2) (get 3) (get 4) (get 5) (get 6) (get 7) (get 8)))

#print axioms reflected_mem

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.OrbitSample
