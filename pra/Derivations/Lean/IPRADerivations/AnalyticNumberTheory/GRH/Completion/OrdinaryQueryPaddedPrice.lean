import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPaddedCosets
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexPaddedRadii
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexUnitPrices
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateUnitProduct

/-! Only the selected rational Gram determinant and the signed volume
correction enter the product on the coordinate table. The exact test
also follows by charging the reader on both sides at each prime. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderPairedSourceConfiguration (Inputs)
open NearRowsCofinal (cutoffCoordinate)
open RationalPositiveCover (top bottom)
open RationalPrimeValuation (cap_mono)
open TerminalIndexStack.BasisExponents (readerAmount)
open TerminalRateAccount (geometryAllowance)
open TerminalRateClearing (denominator)

variable {Γ : List (Fm PTm 1)} (w : RegularWitness) (S : Inputs) (t D : PTm 1)

def priceSource :=
  let a := w.padded S t D
  a.withLinearField.mirrorSeed S t D (a.linearMap S t D)

def priceVolume := (w.priceSource S t D).uniformVolumeAmount S t D

def readerVolume :=
  let z := w.priceSource S t D
  let o := z.orbit
  let J := z.projection.span.reader
  readerAmount (o.basisAllowance S t D) (o.readerPrice J) (o.horizon S t D J)
    (o.selectedRank S t D)

def volumeTest (v : PTm 1) :=
  let z := w.padded S t D
  let a := z.linearBasis S t D
  let C := z.fixedChart S t D
  let d := denominator S cutoffCoordinate t z.M
  let g := geometryAllowance S t a.M D (a.selectedRank S t D) a.frame.trace.columns C
  let q := w.selectedGram S t D
  g.unitTest d C.auxiliary (top q) (bottom q) v

theorem padded_price_iff
    (hr : Γ ⊢[PRAAx] le one (w.orbit.selectedRank S t D) ⋏
      le (w.orbit.selectedRank S t D) w.orbit.frame.trace.columns) :
    (Γ ⊢[PRAAx] w.paddedPrice S t D) ↔
    (Γ ⊢[PRAAx] w.volumeTest S t D (w.priceVolume S t D)) := by
  let z := w.padded S t D
  let a := z.linearBasis S t D
  let C := z.fixedChart S t D
  let d := denominator S cutoffCoordinate t z.M
  let g := geometryAllowance S t a.M D (a.selectedRank S t D) a.frame.trace.columns C
  exact g.unit_test_iff d C.auxiliary (z.computedRadii S t D)
    ((w.priceSource S t D).gammaAmount S t D) (w.priceVolume S t D) _ _
      (w.padded_radii S t D hr) (w.unit_gamma S t D)

theorem price_of_reader
    (hr : Γ ⊢[PRAAx] le one (w.orbit.selectedRank S t D) ⋏
      le (w.orbit.selectedRank S t D) w.orbit.frame.trace.columns)
    (h : Γ ⊢[PRAAx] w.volumeTest S t D (w.readerVolume S t D)) :
    Γ ⊢[PRAAx] w.paddedPrice S t D := by
  apply (w.padded_price_iff S t D hr).mpr
  exact cap_mono (w.unit_volume S t D) h

#print axioms padded_price_iff
#print axioms price_of_reader

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness
