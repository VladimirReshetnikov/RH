import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleOrbitEvidence
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadAggregateOrbitInstances

/-! A second moment criterion at a single sample. Once the elementary dimensions are fixed, it needs one comparison for each translate and the total rational sum. Both refer directly to the compressed packet entries. -/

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
open SpreadInducedAction (index operator)
open SpreadGreedyStack (fields rankBody)
open SpreadRamifiedBudget (accuracy)

variable {Γ : List (Fm PTm 1)} {s : Inputs} {t : PTm 1} (p : OrbitSample s t)
open TerminalContext (Consistent Uses close and_mem)
open SpreadAggregateOrbit (budget_of_raw blocks_of_instances)
open SpreadTranslatedTable (translate)

variable {Ω : Set (Fm PTm 1)}

def accuracyAt := accuracy (TerminalJoinNearBound.base s cutoffCoordinate t)
def scaleAt (h : PTm 1) := p.a.columns*h+p.a.columns*h

def aggregate (h : PTm 1) :=
  p.requirement (SpreadPrefixOrbit.numerator p.T)
    (SpreadActionTests.scale p.T p.a.columns p.d p.y (p.scaleAt h))
    (SpreadAggregateOrbit.allowance p.T (succ (fstT p.y)) p.a.columns p.d p.y (accuracyAt (s := s) (t := t)) (p.scaleAt h))

theorem aggregate_mem (h : PTm 1)
    (max : Maximal Consistent Ω)
    (srcF : source s.leftModulus s.twist ∈ Ω) (srcG : source s.rightModulus s.twist ∈ Ω)
    (large : le (cutoffWithPlaces s t) cutoffCoordinate ∈ Ω)
    (hv : le one p.a.columns ∈ Ω) (hc : le one p.c ∈ Ω)
    (hf : le p.f (TerminalJoinNearBound.base s cutoffCoordinate t) ∈ Ω)
    (hl : le (pw (TerminalJoinNearBound.base s cutoffCoordinate t) (num 9)) (succ p.z) ∈ Ω)
    (hh : le one h ∈ Ω)
    (each : ∀ g : PTm 1, lt g (succ (fstT p.y)) ∈ Ω →
      SpreadAggregateOrbit.error (translate p.T p.a.columns p.d g p.y) p.a.columns p.d
        (accuracyAt (s := s) (t := t)) (p.scaleAt h) ∈ Ω)
    (sum : SpreadAggregateOrbit.raw p.T (succ (fstT p.y)) p.a.columns p.d p.y
      (accuracyAt (s := s) (t := t)) (p.scaleAt h) ∈ Ω) :
    p.aggregate h ∈ Ω := by
  have blocks := blocks_of_instances _ _ _ _ _ _ _ max each
  have pos : le one (p.scaleAt h) ∈ Ω :=
    close max (Γ := [le one p.a.columns,le one h]) (by simp [Uses,hv,hh])
      (le_trans (Common.one_le_mul _ _ Prf.hyp0 Prf.hyp1) (le_add_right _ _))
  have bound := close max (Γ := [le one p.a.columns,
      SpreadAggregateOrbit.raw p.T (succ (fstT p.y)) p.a.columns p.d p.y (accuracyAt (s := s) (t := t)) (p.scaleAt h)])
    (by simp [Uses,hv,sum]) (budget_of_raw p.T (succ (fstT p.y)) p.a.columns p.d p.y
      (accuracyAt (s := s) (t := t)) h Prf.hyp0 Prf.hyp1)
  have check : SpreadAggregateOrbit.checks s cutoffCoordinate t p.T p.j₀ p.a.columns p.c p.z p.f
      (p.a.columns*h) p.request ∈ Ω :=
    and_mem max hv (and_mem max hc (and_mem max hf (and_mem max hl (and_mem max pos
      (and_mem max blocks bound)))))
  let Γ := [source s.leftModulus s.twist,source s.rightModulus s.twist,
    le (cutoffWithPlaces s t) cutoffCoordinate,
    SpreadAggregateOrbit.checks s cutoffCoordinate t p.T p.j₀ p.a.columns p.c p.z p.f (p.a.columns*h) p.request]
  have get (i : Fin Γ.length) : Γ ⊢[PRAAx] Γ.get i := .hyp (List.get_mem _ _)
  exact close max (Γ := Γ) (by simp [Γ,Uses,srcF,srcG,large,check])
    (SpreadAggregateOrbit.orbit s cutoffCoordinate t p.M p.T p.j₀ p.a.columns p.c p.z p.f
      (p.a.columns*h) p.request (get 0) (get 1) (get 2) (get 3))

#print axioms aggregate_mem

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.OrbitSample
