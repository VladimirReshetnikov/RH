import IPRADerivations.Analysis.Polynomials.Products.RationalAddressDecoder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCalibratedInput
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexBoundedAddresses

/-! # Ordinary calibrated input without separate address tests

Give the final decoder slot its own position in the coefficient list
before bounding original addresses. The dictionary now has positive
length for any input. Neither this extension nor the bounding step
changes the field test or the orbit used for greedy selection. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis.RationalAddressMap (decoderList decoder_nonempty)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadRamifiedIndex (RegularWitness OrbitWitness)
open TerminalLatticeSample (fieldInput)

namespace SpreadRamifiedIndex.RegularWitness

variable {Γ : List (Fm PTm 1)} (w : RegularWitness) (S : Inputs) (t D : PTm 1)

def withDecoder : RegularWitness :=
  { w with frame := { w.frame with cut := decoderList w.frame.cut } }

def decoded := w.withDecoder.withBoundedAddresses S t D

theorem decoded_orbit :
    (w.decoded S t D).orbit.orbitData S t D = w.orbit.orbitData S t D := by
  unfold decoded
  rw [bounded_orbit]
  simp only [withDecoder,orbit,OrbitWitness.orbitData,OrbitWitness.basicData,
    OrbitWitness.sourceShape,OrbitWitness.matrixData]

theorem decoded_field :
    let a := (w.decoded S t D).orbit
    fieldInput a.profile a.frame.cut (a.selectedRank S t D) =
      fieldInput w.orbit.profile w.frame.cut (w.orbit.selectedRank S t D) := by
  simp only [decoded,withBoundedAddresses,withDecoder,orbit,OrbitWitness.profile,fieldInput,
    TerminalLatticeSample.fixed,TerminalCorrectedGram.Data.fieldTest,TerminalCorrectedGram.Data.F]

theorem decoded_addresses
    (ranks : Γ ⊢[PRAAx] le one (w.orbit.selectedRank S t D) ⋏
      le (w.orbit.selectedRank S t D) w.orbit.frame.trace.columns) :
    Γ ⊢[PRAAx] (w.decoded S t D).originalAddresses S t D :=
  w.withDecoder.bounded_addresses S t D ranks (decoder_nonempty w.frame.cut)

end SpreadRamifiedIndex.RegularWitness

namespace OrdinaryInvolutionBounded

open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)

variable (r : Request) (w : RegularWitness)

theorem decoded_input (U C K : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (orbit : [r.supplyGuard r.tailOrder] ⊢[PRAAx] w.orbit.orbitData r.movingInputs
      (movingOrder r.tailOrder) (fieldDiscriminant r.movingInputs))
    (field : [r.supplyGuard r.tailOrder] ⊢[PRAAx] fieldInput w.orbit.profile w.frame.cut
      (w.orbit.selectedRank r.movingInputs (movingOrder r.tailOrder) (fieldDiscriminant r.movingInputs))) :
    let S := r.movingInputs
    let t := movingOrder r.tailOrder
    let D := fieldDiscriminant S
    let b := w.decoded S t D
    let o := ((b.reflected S t D K U C).uniformQuote S t D K).orbit
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] fieldInput o.profile o.frame.cut (o.selectedRank S t D) ⋏
      o.addressTests S t D := by
  intro S t D b o
  have rank := query_rank_bounds r w hN orbit
  exact reflected_input r b U C K hN ((w.decoded_orbit S t D).symm ▸ orbit)
    ((w.decoded_field S t D).symm ▸ field) (w.decoded_addresses S t D rank)

#print axioms decoded_input

end OrdinaryInvolutionBounded

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
