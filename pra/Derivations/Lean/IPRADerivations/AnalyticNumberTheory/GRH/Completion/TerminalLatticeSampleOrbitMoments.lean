import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleOrbitPlan
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPrefixOrbitInduced

/-! Two orbit producers on the identical sample program, translates and outer request. The projector choice computes the numerator, scale and moment from the program and a single error scale. -/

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

def requirement (P : PTm 2) (H W : PTm 1) :=
  orbitRequirements s t p.M p.T P p.j₀ p.a.columns p.c p.z p.f H W p.request

def prefixTests (perm inv U : PTm 2) (H : PTm 1) :=
  SpreadPrefixOrbit.checks s cutoffCoordinate t p.T perm inv U p.j₀ p.a.columns p.c p.z p.f H p.request

def projector (H : PTm 1) :=
  p.requirement (SpreadPrefixOrbit.numerator p.T)
    (SpreadActionTests.scale p.T p.a.columns p.d p.y H) (SpreadPrefixOrbit.moment p.T p.d p.y)

theorem orbit_of_moments (perm inv U : PTm 2) (H : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (a : Γ ⊢[PRAAx] p.prefixTests perm inv U H) : Γ ⊢[PRAAx] p.projector H :=
  SpreadPrefixOrbit.orbit s cutoffCoordinate t p.M p.T perm inv U
    p.j₀ p.a.columns p.c p.z p.f H p.request srcF srcG large a

theorem orbit_of_stack (X : SpreadGramEntries.Coordinates) (B perm inv : PTm 2) (H L : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (a : Γ ⊢[PRAAx] SpreadStackOrbit.checks s cutoffCoordinate t p.M X p.T B perm inv
      p.j₀ p.a.columns p.c p.z p.f H L p.request) :
    Γ ⊢[PRAAx] p.requirement (SpreadGreedyGram.numerator X (rankBody p.T)) H
      (SpreadGramOrbit.moment B p.d p.y) :=
  SpreadStackOrbit.orbit s cutoffCoordinate t p.M X p.T B perm inv
    p.j₀ p.a.columns p.c p.z p.f H L p.request srcF srcG large a

#print axioms orbit_of_moments
#print axioms orbit_of_stack

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.OrbitSample
