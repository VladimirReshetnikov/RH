import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleOrbitLevels
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectedOrbitMoment

/-! Test the original packet by its enlarged second moment, the source action on each subgroup element, and the two discarded shares. The numerical source and dimension bounds follow from the sample. -/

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
open SpreadProjectedOrbit (Links price covariance arithmetic identity_mem)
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

theorem bessel_mem (s₀ : Links 1) (perm inv U : PTm 2) (P Q : PTm 1)
    (index V : PTm 2) (J L z : PTm 1)
    (max : Maximal Consistent Ω)
    (srcF : source s.leftModulus s.twist ∈ Ω) (srcG : source s.rightModulus s.twist ∈ Ω)
    (large : le (cutoffWithPlaces s t) cutoffCoordinate ∈ Ω)
    (hv : le one p.a.columns ∈ Ω) (hc : le one p.c ∈ Ω)
    (hf : le p.f (TerminalJoinNearBound.base s cutoffCoordinate t) ∈ Ω)
    (hl : le (pw (TerminalJoinNearBound.base s cutoffCoordinate t) (num 9)) (succ p.z) ∈ Ω)
    (sq : shape p.Q p.a.columns p.R ∈ Ω) (iso : coisometry p.Q p.a.columns p.R ∈ Ω)
    (act : action p.ambientPacket perm inv U (succ p.j₀) p.R p.d p.inner ∈ Ω)
    (hj : le one J ∈ Ω)
    (cov : ∀ g : PTm 1, lt g J ∈ Ω → covariance p.ambientPacket index V p.R p.d p.inner z g ∈ Ω)
    (cap : arithmetic p.ambientPacket index V p.R J L p.d p.inner
      (TerminalJoinNearBound.base s cutoffCoordinate t) z ∈ Ω)
    (hp : orthogonal P p.R ∈ Ω) (hq : orthogonal Q p.R ∈ Ω)
    (both : same (gram p.Q p.a.columns p.R) (rightMap P Q p.R p.R p.R) p.R p.R ∈ Ω)
    (a : p.levelShare P Ω) (b : p.levelShare Q Ω)
    (h : price s₀ p.ambientPacket perm (succ p.j₀) p.R p.d p.inner
      (TerminalJoinNearBound.base s cutoffCoordinate t) p.a.columns ∈ Ω) :
    p.projectedOrbit (accuracyAt (s := s) (t := t)) ∈ Ω := by
  let Δ := [source s.leftModulus s.twist,source s.rightModulus s.twist,
    le (cutoffWithPlaces s t) cutoffCoordinate,le one p.c]
  have get (i : Fin Δ.length) : Δ ⊢[PRAAx] Δ.get i := .hyp (List.get_mem _ _)
  have use : Uses Ω Δ := by simp [Δ,Uses,srcF,srcG,large,hc]
  have hn := close max use (nine (s := s) (t := t) (get 0) (get 1) (get 2))
  have hd : le one p.d ∈ Ω :=
    close max use (Common.one_le_mul _ _ (get 3) (pw_one_le (Common.one_le_succ p.z) p.f))
  have dev := identity_mem p.ambientPacket index V p.R J L p.d p.inner
    (TerminalJoinNearBound.base s cutoffCoordinate t) z max hd hj hn cov cap
  exact p.levels_mem s₀ perm inv U P Q max srcF srcG large hv hc hf hl sq iso act dev hp hq both a b h

#print axioms bessel_mem

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.OrbitSample
