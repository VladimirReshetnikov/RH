import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelPrimeSummand

/-! Recover a contributing unit place and exponent from the actual two-family gain numerator. Keep the class-one mask and the different source weights separate. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelPrimes

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalModelInstances (all_iff)
open TerminalContext (close Uses)
open TerminalRateAccount (prepend item)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalGainPrice (at_variable)
open Primes (prime)
open TerminalOriginalPrimeGainSum (data placeData aBody totalBody powerBody power_term_at
  a_body_at total_body_at gainNumerator unitMask classOneMask localSum)
open TerminalOriginalPrimeGain (selected partner gainRow)
open TerminalLocalPrimeGain (multiplicity positivePart)
open GaussianRootSchedule (binaryLength)
open PrimeRemainderPlaceWeights (placeWeight)
open Products (fact)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (s : SourceData)

def gain (p : PTm 1) :=
  gainNumerator s.twist p s.modulus s.conductor s.places s.near s.far s.base s.lifts s.rank

def weight (τ : PTm 1) := placeWeight (selected s.places τ) s.near s.far s.base

def sourceAt (Ω : Set (Fm PTm 1)) (τ Y : PTm 1) :=
  lt τ s.conductor ∈ Ω ∧ (unitMask s.conductor τ ≐ zero) ∉ Ω ∧
    (((classOneMask s.modulus τ ≐ zero) ∉ Ω ∧ Y = s.near*s.base) ∨
     ((s.rank ≐ zero) ∉ Ω ∧ Y = weight s τ))

theorem place (gen : Generated M x) (p : PTm 1) (h : (gain s p ≐ zero) ∉ theory M x) :
    let z := data s.twist p s.conductor s.places s.near s.far s.base
    ∃ τ Y : PTm 1, sourceAt s (theory M x) τ Y ∧ (localSum s.far z Y τ ≐ zero) ∉ theory M x := by
  intro z
  unfold gain gainNumerator at h
  rcases parts (factors h).2 with first | second
  · obtain ⟨τ,inside,hit⟩ := summand gen _ _ _ first
    have hs := factors (read_at hit (a_body_at s.twist p s.modulus s.conductor s.places
      s.near s.far s.base τ))
    exact ⟨τ,_,⟨inside,(factors hs.1).1,Or.inl ⟨(factors hs.1).2,rfl⟩⟩,hs.2⟩
  · obtain ⟨rank,total⟩ := factors second
    obtain ⟨τ,inside,hit⟩ := summand gen _ _ _ total
    have hs := factors (read_at hit (total_body_at s.twist p s.conductor s.places
      s.near s.far s.base τ))
    exact ⟨τ,_,⟨inside,hs.1,Or.inr ⟨rank,rfl⟩⟩,hs.2⟩

theorem contributor (gen : Generated M x) (p : PTm 1) (h : (gain s p ≐ zero) ∉ theory M x) :
    ∃ τ Y e : PTm 1, sourceAt s (theory M x) τ Y ∧ lt e (binaryLength s.far) ∈ theory M x ∧
      (gainRow s.twist p e s.conductor s.places s.near s.far s.base Y τ ≐ zero) ∉ theory M x := by
  obtain ⟨τ,Y,source,hits⟩ := place s gen p h
  unfold localSum at hits
  obtain ⟨e,inside,hit⟩ := summand gen _ _ _ hits
  exact ⟨τ,Y,e,source,inside,read_at hit (power_term_at _ _ _ _ _ _ _ _ _ _)⟩

#print axioms place
#print axioms contributor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelPrimes
