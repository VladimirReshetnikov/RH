import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelPrimeCutoffs
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelPrimeThreshold

/-! Compute the two possible power ranges from a contributing row. A class-one row uses the cutoff of its partner. A direction row must cross from a selected place to an unselected partner. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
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

def mark (p e τ : PTm 1) := selected s.places (partner s.conductor p e τ)

def ranges (Ω : Set (Fm PTm 1)) (p e τ : PTm 1) :=
  ((classOneMask s.modulus τ ≐ zero) ∉ Ω ∧
    lt (pw p e) (placeCutoff (mark s p e τ) s.near s.far) ∈ Ω) ∨
  ((s.rank ≐ zero) ∉ Ω ∧ (selected s.places τ ≐ one) ∈ Ω ∧ (mark s p e τ ≐ zero) ∈ Ω ∧
    lt (s.near*pw p e) s.far ∈ Ω)

theorem classify (p e τ Y : PTm 1) (ok : valid s (var 0) ∈ theory M x)
    (hp : prime p ∈ theory M x) (source : sourceAt s (theory M x) τ Y)
    (h : lt (pw p e*placeWeight (mark s p e τ) s.near s.far s.base) Y ∈ theory M x) :
    ranges s (theory M x) p e τ ∧ lt (pw p e) s.far ∈ theory M x := by
  simp only [valid,at_variable] at ok
  have use := prepend hp (prepend ok (by simp [Uses] : Uses (theory M x) []))
  have validAt := item use 1
  have hq := validAt.andE₁
  have hx := validAt.andE₂.andE₁
  have hN := validAt.andE₂.andE₂.andE₁
  have hb := validAt.andE₂.andE₂.andE₂.andE₁
  have div := validAt.andE₂.andE₂.andE₂.andE₂.andE₁
  have base := le_trans Common.one_le_two (item use 0).andE₁
  have pos := pw_one_le base e
  have w := (place_weight_bounds (mark s p e τ) _ _ _ _ hq hx hN hb div).andE₂.andE₂.andE₂
  rcases source.2.2 with ⟨cls,rfl⟩ | ⟨rank,rfl⟩
  · have more := prepend h use
    have below := Order.lt_of_mul_lt_mul_right (lt_congr (.eqRefl _) w.wk.eqSymm (item more 0))
    exact ⟨Or.inl ⟨cls,close (maximal M x) more below⟩,
      close (maximal M x) more (lt_of_lt_of_le below (cuts _ _ _ hN.wk).andE₂)⟩
  · have more := prepend h use
    have cross := direction_cut s.conductor s.places s.near s.far s.base (pw p e) τ
      (partner s.conductor p e τ) hq.wk hx.wk hN.wk hb.wk div.wk pos.wk (item more 0)
    have live := close (maximal M x) more cross
    have lower := le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (pw p e) hx)
    exact ⟨Or.inr ⟨rank,live.1,live.2⟩,
      close (maximal M x) more (lt_of_le_of_lt lower.wk cross.andE₂.andE₂)⟩

#print axioms classify

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelPrimes
