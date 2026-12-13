import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelPrimeProfile

/-! A positive debit requires both a full rounding unit above the loss and an actual contributing unit place with a prime power in one of the two possible ranges. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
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
open PrimeRemainderPlaceWeights (placeCutoff place_weight_bounds)
open TerminalStandardTail (valid)
open TerminalSourceGain (scale)
open GammaEulerMesh (factorial_positive)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (s : SourceData)

def contributes (Ω : Set (Fm PTm 1)) (p : PTm 1) :=
  le (scale s+inst2 s.signed.neg p (var 0)) (gain s p*(s.baseLogDen*s.baseLogDen)) ∈ Ω ∧
  le (two*fact s.far) (gain s p) ∈ Ω ∧
  ∃ τ e : PTm 1, lt τ s.conductor ∈ Ω ∧ (gcd τ s.conductor ≐ one) ∈ Ω ∧
    le one e ∈ Ω ∧ lt e (binaryLength s.far) ∈ Ω ∧ lt (pw p e) s.far ∈ Ω ∧
    ((p ≐ s.twist) ∈ Ω ∨ (inst2 quadM p s.twist ≐ one) ∈ Ω ∧ (par e ≐ one) ∈ Ω) ∧
    ranges s Ω p e τ

theorem support (gen : Generated M x) (ok : valid s (var 0) ∈ theory M x)
    (P τ h r u v p : PTm 1) (hp : prime p ∈ theory M x)
    (positive : let d := charge s P τ h r u v p; lt d.neg d.pos ∈ theory M x) :
    contributes s (theory M x) p := by
  have bad : neg (zle (charge s P τ h r u v p) (ZT.ofNat zero)) ∈ theory M x :=
    (positive_iff _).mp positive
  have ok' := ok
  simp only [valid,at_variable] at ok'
  have use := prepend bad (prepend ok' (by simp [Uses] : Uses (theory M x) []))
  have hf := (item use 1).andE₂.andE₂.andE₂.andE₂.andE₂
  have hd := Common.one_le_mul _ _ (Common.one_le_mul _ _ Common.one_le_two
    (factorial_positive s.far)) (Common.one_le_mul _ _ hf hf)
  have net := threshold s P τ h r u v p hd (item use 0)
  have pos := unit_gain s P τ h r u v p hf (item use 0)
  have nonzero : neg (gain s p ≐ zero) ∈ theory M x := close (maximal M x) use
    (OrderTactics.ne_zero_of_one_le (le_trans
      (Common.one_le_mul _ _ Common.one_le_two (factorial_positive _)) pos))
  obtain ⟨a,Y,e,src,inside,hit⟩ := contributor s gen p nonzero
  have unit : (gcd a s.conductor ≐ one) ∈ theory M x := by
    by_contra no
    have ne : neg (gcd a s.conductor ≐ one) ∈ theory M x := no
    exact src.2.1 (close (maximal M x) (prepend ne (by simp [Uses] : Uses (theory M x) []))
      (eqb_of_ne .hyp0))
  have hn : neg (gainRow s.twist p e s.conductor s.places s.near s.far s.base Y a ≐ zero)
      ∈ theory M x := hit
  have more := prepend hn (prepend hp use)
  have facts := close (maximal M x) more (power_support s.twist p e s.conductor s.places
    s.near s.far s.base Y a (le_trans Common.one_le_two (item more 1).andE₁) (item more 0))
  have range := classify s p e a Y ok hp src facts.2.2
  exact ⟨close (maximal M x) use net,close (maximal M x) use pos,a,e,src.1,unit,
    facts.1,inside,range.2,facts.2.1,range.1⟩

#print axioms support

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelPrimes
