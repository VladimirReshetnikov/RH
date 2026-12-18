import IPRADerivations.Analysis.Polynomials.Determinants.RationalEmbedding.RationalReaderProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPaddedPrice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMeasuredFloor

/-! # The graph divisor also bounds the benefit of the fixed reader

A successful test charging the fixed reader on both sides implies the
same necessary inequality as for measured columns, with the original
reader horizon and the original geometric allowance.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 35000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open Primes (prime)
open RationalMatrixValuation (optimalScale)
open RationalPolynomialDiagonal (pairedAmount reader_cap)
open RationalPrimeValuation (value supportBound)
open RationalPrimeValuationOrder (zle_refl)
open TerminalRateAccount (geometryAllowance)
open TerminalRateClearing (denominator)

variable {Γ : List (Fm PTm 1)} (w : RegularWitness) (S : Inputs) (t D : PTm 1)

def readerHorizon := (w.priceSource S t D).orbit.horizon S t D w.projection.span.reader

def readerSource :=
  let z := w.orbit.basisAllowance S t D
  pairedAmount (-z) (-z) (var 0) (w.readerHorizon S t D) (w.orbit.selectedRank S t D)

def readerFloor :=
  let z := w.padded S t D
  let a := z.linearBasis S t D
  let C := z.fixedChart S t D
  let d := denominator S cutoffCoordinate t z.M
  let g := geometryAllowance S t a.M D (a.selectedRank S t D) a.frame.trace.columns C
  g.unitTest d C.auxiliary one one (w.orbit.indexVolume S t D (w.readerSource S t D))

private theorem at_variables (j : ZT 2) : j.subst ![var 0,Syn.shift (var 0 : PTm 1)] = j := by
  change (⟨inst2 j.pos (var 0) (var 1),inst2 j.neg (var 0) (var 1)⟩ : ZT 2) = j
  rw [inst2_vars,inst2_vars]

theorem reader_floor (orbit : Γ ⊢[PRAAx] w.orbit.orbitData S t D)
    (h : Γ ⊢[PRAAx] w.volumeTest S t D (w.readerVolume S t D)) :
    Γ ⊢[PRAAx] w.readerFloor S t D := by
  let J := w.projection.span.reader
  let j := w.orbit.readerPrice J
  let z := w.orbit.basisAllowance S t D
  let N := w.readerHorizon S t D
  let m := w.orbit.maps.target
  let L := w.orbit.maps.rows
  have big : Γ ⊢[PRAAx] le (supportBound J) N :=
    le_trans (le_add_right _ _) (le_add_left _ _)
  have test : Γ ⊢[PRAAx] Fm.all (prime (var 0) ⟶ lt (var 0) (Syn.shift N) ⟶
      zle (value (var 0) (optimalScale (var 0) (Syn.shift J) (Syn.shift m) (Syn.shift L)))
        (j.subst ![var 0,Syn.shift (var 0 : PTm 1)])) := by
    rw [at_variables]
    exact .allI (.impI (.impI (zle_refl _)))
  exact reader_cap j z (x := var 0) w.projection.span.reader_left
    (w.selected_full S t D orbit) big test h

#print axioms reader_floor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness
