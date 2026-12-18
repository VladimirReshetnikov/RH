import IPRADerivations.Analysis.Polynomials.Products.RationalDecoderPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryBoundedInput
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexUnitDictionary
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexLinearRank

/-! # Preserve the first two coefficients through the linear construction

The decoder retains both unit slots. Appending the two ratios and then
the selected basis does not move either slot. -/

set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalMonicReduction (singleton_length)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalAddressMap (decoderList decoder_stores)

namespace TerminalLatticeSample

variable {n : ℕ} {Γ : List (Fm PTm n)} {L : PTm n}

theorem unit_decoder (h : Γ ⊢[PRAAx] unitEntries L) :
    Γ ⊢[PRAAx] unitEntries (decoderList L) ⋏ le two (length (decoderList L)) := by
  have after := decoder_stores h.andE₂
  refine .andI (.andI (decoder_stores h.andE₁) after) ?_
  exact le_congr ((congrAdd (.eqRefl one) (singleton_length _)).eqTrans (by ipra_ring))
    (.eqRefl _) after.andE₁

end TerminalLatticeSample

namespace SpreadRamifiedIndex.RegularWitness

open TerminalLatticeSample (unitEntries unitList unit_entries unit_append unit_decoder)

variable {Γ : List (Fm PTm 1)} (w : RegularWitness) (S : Inputs) (t D : PTm 1)

theorem unit_cut_of_entries (h : Γ ⊢[PRAAx] unitEntries w.frame.cut) :
    let a := (w.decoded S t D).linearBasis S t D
    Γ ⊢[PRAAx] unitEntries a.frame.cut ⋏ le two (length (decoderList w.frame.cut)) := by
  intro a
  have e := unit_decoder h
  refine .andI ?_ e.andE₂
  simp only [a,linearBasis,withLinearField,mirrorSeed,uniformRatios,orbit,computedRatios,
    withRatios,OrbitWitness.withRatios,OrbitWitness.withBasis,TerminalTraceGram.Data.basisCut,
    TerminalLatticeSample.ratioList,decoded,withBoundedAddresses,withDecoder]
  exact unit_append _ (unit_append _ (unit_append _ e.andE₁))

theorem unit_cut (h : w.frame.cut = unitList) :
    let a := (w.decoded S t D).linearBasis S t D
    Γ ⊢[PRAAx] unitEntries a.frame.cut ⋏ le two (length (decoderList w.frame.cut)) :=
  w.unit_cut_of_entries S t D (h.symm ▸ unit_entries)

#print axioms unit_cut_of_entries
#print axioms unit_cut

end SpreadRamifiedIndex.RegularWitness

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
