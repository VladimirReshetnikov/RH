import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleOrbitAggregate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectedOrbitRequirements
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectedOrbitLinks

/-! The unrestricted height comparison uses the original sample packet program and its actual greedy request. All rank and grid choices are unchanged. -/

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

def projectedScale (H : PTm 1) := SpreadActionTests.scale p.T p.a.columns p.d p.y H

def projectedMoment (H : PTm 1) := p.a.columns*SpreadTranslatedMoment.limit (succ (fstT p.y))
  p.d (accuracyAt (s := s) (t := t)) (p.projectedScale H)

def projectedOrbit (H : PTm 1) :=
  p.requirement (SpreadProjectedOrbit.numerator p.T) (p.a.columns*p.projectedScale H) (p.projectedMoment H)

def projectionTests (H : PTm 1) :=
  SpreadProjectedOrbit.checks s cutoffCoordinate t p.T p.j₀ p.a.columns p.c p.z p.f H p.request

theorem orbit_of_projection (H : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (e : Γ ⊢[PRAAx] p.projectionTests H) :
    Γ ⊢[PRAAx] p.projectedOrbit H :=
  SpreadProjectedOrbit.orbit s cutoffCoordinate t p.M p.T p.j₀ p.a.columns p.c p.z p.f H p.request
    srcF srcG large e

theorem nine
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate) :
    Γ ⊢[PRAAx] le (num 9) (TerminalJoinNearBound.base s cutoffCoordinate t) := by
  ipra_rcases SpreadWeightLogNear.far_cutoff_guards s cutoffCoordinate t srcF srcG large as ⟨hN,hQ,fit⟩
  refine le_trans ?_ (SpreadWeightLogLevel.weight_base_size _ _ hQ hN fit)
  have k : Γ ⊢[PRAAx] le (num 9) (pw two (num 81)) := by
    refine le_trans ?_ (pw_le_pw_exp Common.one_le_two (show Γ ⊢[PRAAx] le (num 4) (num 81) by ipra_le!))
    exact le_congr (.eqRefl _) (pw_numeral 2 4).eqSymm
      (by ipra_le! : Γ ⊢[PRAAx] le (num 9) (num 16))
  have m := pw_one_le (le_trans Common.one_le_two hN) (num 40)
  exact le_congr (Common.mul_one_right _) (.eqRefl _) (Common.mul_le_mul k m)

theorem projected_mem {Ω : Set (Fm PTm 1)} (H : PTm 1)
    (max : Maximal Consistent Ω)
    (srcF : source s.leftModulus s.twist ∈ Ω) (srcG : source s.rightModulus s.twist ∈ Ω)
    (large : le (cutoffWithPlaces s t) cutoffCoordinate ∈ Ω)
    (e : p.projectionTests H ∈ Ω) : p.projectedOrbit H ∈ Ω := by
  let Δ := [source s.leftModulus s.twist,source s.rightModulus s.twist,
    le (cutoffWithPlaces s t) cutoffCoordinate,p.projectionTests H]
  have get (i : Fin Δ.length) : Δ ⊢[PRAAx] Δ.get i := .hyp (List.get_mem _ _)
  exact close max (Γ := Δ) (by simp [Δ,Uses,srcF,srcG,large,e])
    (p.orbit_of_projection H (get 0) (get 1) (get 2) (get 3))

#print axioms orbit_of_projection
#print axioms nine
#print axioms projected_mem

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.OrbitSample
