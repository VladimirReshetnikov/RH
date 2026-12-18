import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMeasuredPrime
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexUnitPrices

/-! # All local readings with the measured support

Both packets store the measured columns. At a prime the identity
readout costs nothing. For the binary dictionary the two other
costs are nonpositive, so only the rounded source exponent determines
the horizon. -/

set_option autoImplicit false
set_option maxHeartbeats 990000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open Primes (prime)
open RationalAddressMap (decoderList)
open RationalMatrixAlgebra (identityMat)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalIndexStack (needed)
open TerminalIndexStack.BasisExponents (measured_prime uniformAmount corrected correction
  gammaRange primaryRanges primaryTests unit_costs)
open TerminalLatticeSample (fieldInput unitList)
open TerminalStandardTail (valid nonpositive subst_valid)
open TerminalWeightedWitness (read)

variable {Γ : List (Fm PTm 1)} (w : OrbitWitness) (S : Inputs) (t D : PTm 1)

def measuredProfile : TerminalTraceGram.Data 1 := { w.frame.trace with support := w.maps.rows }

def measuredHorizon := (data S cutoffCoordinate t w.M (level S cutoffCoordinate t D)).far

def measuredAddresses :=
  gammaRange w.measuredProfile w.frame.cut (w.selectedRank S t D) ⋏
    primaryRanges w.measuredProfile w.frame.cut

def measuredVolume :=
  uniformAmount w.measuredProfile w.frame.cut (w.selectedRank S t D) (w.basisAllowance S t D)
    (ZT.ofNat zero) (w.measuredHorizon S t D)

def measuredMixed :=
  correction w.measuredProfile w.frame.cut (w.selectedRank S t D) (w.selectedW S t D)
    (w.basisAllowance S t D) (ZT.ofNat zero) (w.measuredHorizon S t D)

def measuredReadings :=
  let a := data S cutoffCoordinate t w.M (level S cutoffCoordinate t D)
  let r := w.selectedRank S t D
  let f := corrected w.measuredProfile w.frame.cut r (w.selectedW S t D)
    (w.basisAllowance S t D) (ZT.ofNat zero) (w.measuredHorizon S t D)
  readings a w.frame.power (w.scheduledSteps S t D) w.maps.width w.maps.width
    zero zero f (w.selectedW S t D) w.maps.rows r (w.measuredMixed S t D)

variable (cut : w.frame.cut = decoderList unitList) (deg : w.measuredProfile.degree = one)
  (id : w.measuredProfile.filling = identityMat w.measuredProfile.coordinates)
  (sq : w.measuredProfile.rows = w.measuredProfile.coordinates)

include cut deg id sq

theorem measured_outside {Δ : List (Fm PTm 2)}
    (ok : Δ ⊢[PRAAx] valid (data S cutoffCoordinate t w.M (level S cutoffCoordinate t D)) (var 1))
    (hp : Δ ⊢[PRAAx] prime (var 0))
    (big : Δ ⊢[PRAAx] le (Syn.shift (w.measuredHorizon S t D)) (var 0)) :
    Δ ⊢[PRAAx] primaryTests w.measuredProfile w.frame.cut (w.selectedRank S t D) (var 0) (var 1)
      (w.basisAllowance S t D) (ZT.ofNat zero) zero := by
  let o := data S cutoffCoordinate t w.M (level S cutoffCoordinate t D)
  have far : Δ ⊢[PRAAx] le (scalarAt o.far (var 1)) (var 0) := by
    rw [show (var 1 : PTm 2) = Syn.shift (var 0 : PTm 1) from rfl, read]
    exact big
  have gain : Δ ⊢[PRAAx] zle (ZT.ofNat zero) (w.basisAllowance S t D) :=
    RationalPrimeValuationOrder.zle_neg (nonpositive o _ _ ok far)
  have h := unit_costs w.measuredProfile (w.selectedRank S t D) (var 1) (ZT.ofNat zero) zero hp deg id sq
  rw [cut]
  unfold primaryTests
  exact .andI (RationalPrimeValuationOrder.zle_trans h.andE₁ gain)
    (by ipra_zle zsl h.andE₂ + zsl gain)

theorem measured_readings
    (ok : Γ ⊢[PRAAx] valid (data S cutoffCoordinate t w.M (level S cutoffCoordinate t D)) (var 0))
    (field : Γ ⊢[PRAAx] fieldInput w.measuredProfile w.frame.cut (w.selectedRank S t D))
    (addr : Γ ⊢[PRAAx] w.measuredAddresses S t D)
    (hh : Γ ⊢[PRAAx] le one w.measuredProfile.rows) (hs : Γ ⊢[PRAAx] le one w.maps.rows)
    (hk : Γ ⊢[PRAAx] le one (w.selectedRank S t D))
    (hr : Γ ⊢[PRAAx] le (w.selectedRank S t D) w.measuredProfile.columns) :
    Γ ⊢[PRAAx] w.measuredReadings S t D := by
  have hm : Γ ⊢[PRAAx] le one w.measuredProfile.degree := field.andE₁
  have modp := fixed_modulus w.measuredProfile w.frame.cut (w.selectedRank S t D) field
  unfold measuredReadings readings needed
  ipra_enter [hi,hp,bad] with [ok,hm,hh,hs,hk,hr] using [subst_valid]
  exact measured_prime w.measuredProfile w.frame.cut (w.selectedRank S t D)
    w.maps.measurement (w.selectedBasis S t D) w.maps.target (w.basisAllowance S t D)
    (w.measuredHorizon S t D) hp hm (modp.allOpen.wk.wk.wk.impE hp) hh hs hk hr
    addr.andE₁.shift.wk.wk.wk addr.andE₂.shift.wk.wk.wk
    (.impI (w.measured_outside S t D cut deg id sq ok.wk hp.wk .hyp0))

#print axioms measured_readings

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness
