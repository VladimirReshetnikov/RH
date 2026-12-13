import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleOrbitAction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalContextProjection

/-! Both orbit certificates give the exact membership used in the rate and sample records. Each producer needs only its own tests and the source hypotheses. -/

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
variable {Ω : Set (Fm PTm 1)}

open TerminalContext (Consistent Uses close)

private theorem carry {a : Fm PTm 1} (ha : a ∈ Ω) (h : Uses Ω Γ) : Uses Ω (a :: Γ) := by
  simpa only [Uses,List.forall_mem_cons] using And.intro ha h

private theorem read (_ : Uses Ω Γ) (i : Fin Γ.length) : Γ ⊢[PRAAx] Γ.get i :=
  .hyp (List.get_mem _ _)

theorem stack_mem (X : SpreadGramEntries.Coordinates) (B perm inv : PTm 2) (H L : PTm 1)
    (max : Maximal Consistent Ω)
    (srcF : source s.leftModulus s.twist ∈ Ω) (srcG : source s.rightModulus s.twist ∈ Ω)
    (large : le (cutoffWithPlaces s t) cutoffCoordinate ∈ Ω)
    (a : SpreadStackOrbit.checks s cutoffCoordinate t p.M X p.T B perm inv
      p.j₀ p.a.columns p.c p.z p.f H L p.request ∈ Ω) :
    p.requirement (SpreadGreedyGram.numerator X (rankBody p.T)) H
      (SpreadGramOrbit.moment B p.d p.y) ∈ Ω := by
  have use := carry srcF <| carry srcG <| carry large <| carry a (by simp [Uses] : Uses Ω [])
  exact close max use (p.orbit_of_stack X B perm inv H L
    (read use 0) (read use 1) (read use 2) (read use 3))

theorem moments_mem (perm inv U : PTm 2) (H : PTm 1)
    (max : Maximal Consistent Ω)
    (srcF : source s.leftModulus s.twist ∈ Ω) (srcG : source s.rightModulus s.twist ∈ Ω)
    (large : le (cutoffWithPlaces s t) cutoffCoordinate ∈ Ω)
    (a : p.prefixTests perm inv U H ∈ Ω) : p.projector H ∈ Ω := by
  have use := carry srcF <| carry srcG <| carry large <| carry a (by simp [Uses] : Uses Ω [])
  exact close max use (p.orbit_of_moments perm inv U H
    (read use 0) (read use 1) (read use 2) (read use 3))

theorem original_mem (perm inv U : PTm 2) (h w : PTm 1)
    (max : Maximal Consistent Ω)
    (srcF : source s.leftModulus s.twist ∈ Ω) (srcG : source s.rightModulus s.twist ∈ Ω)
    (large : le (cutoffWithPlaces s t) cutoffCoordinate ∈ Ω)
    (a : p.originalTests perm inv U h w ∈ Ω) : p.projector (h+h+w) ∈ Ω := by
  have use := carry srcF <| carry srcG <| carry large <| carry a (by simp [Uses] : Uses Ω [])
  exact close max use (p.orbit_of_original perm inv U h w
    (read use 0) (read use 1) (read use 2) (read use 3))

#print axioms stack_mem
#print axioms moments_mem
#print axioms original_mem

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.OrbitSample
