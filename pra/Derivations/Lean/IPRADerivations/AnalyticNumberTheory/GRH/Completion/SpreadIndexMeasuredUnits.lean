import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSquareTest
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFullProduct
import IPRADerivations.Analysis.Polynomials.Products.RationalIdentityAddress
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMeasuredAssembly

/-! # Unit packets on the measured rows

The number of coordinate classes and the size of the mirror dictionary
use the measured dimension. Neither the greedy selection nor its input
changes. The left inverse of the measurement preserves full rank. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 35000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (identity)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalAddressMap (decoderList decoder_nonempty identity_preserves)
open RationalFullRankSolver (fullColumns full_of_left_inverse full_columns_mul)
open RationalMatrixAlgebra (identityMat)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalLatticeSample (fieldInput linearField linear_field mirrorTrace unitList unitPackets
  boundedPackets bounded_auxiliary bounded_primary reflected_auxiliary_range reflected_primary)
open TerminalReferenceGram (budget)
open TerminalStandardTail (valid)

variable {Γ : List (Fm PTm 1)}

namespace OrbitWitness

variable (w : OrbitWitness) (S : Inputs) (t D : PTm 1)

def measuredSize :=
  length (decoderList unitList) + one + one + w.maps.rows * w.selectedRank S t D

def measuredUnits : OrbitWitness :=
  let X := w.maps.rows
  let v := w.frame.trace.columns
  let r := w.selectedRank S t D
  let L := decoderList (unitList : PTm 1)
  let P := boundedPackets L (unitPackets X v) (X+v) v one one X r
  let a := linearField { w.measuredProfile with
    classes := X+v, rows := one, coordinates := one, group := one
    filling := identityMat one, original := P }
  let T := w.measuredSize S t D
  let J := a.coordinates * (budget a.filling a.rows a.coordinates * one)
  { w with frame := { w.frame with
    trace := mirrorTrace a r (identity (succ T)) T, cut := L, i := zero, J := J } }

theorem measured_units_orbit :
    (w.measuredUnits S t D).orbitData S t D = w.orbitData S t D := rfl

theorem measured_units_input :
    let a := w.measuredUnits S t D
    Γ ⊢[PRAAx] fieldInput a.measuredProfile a.frame.cut (a.selectedRank S t D) := by
  intro a
  exact linear_field a.measuredProfile a.frame.cut (a.selectedRank S t D)

theorem measured_units_addresses
    (hr : Γ ⊢[PRAAx] le one (w.selectedRank S t D) ⋏
      le (w.selectedRank S t D) w.frame.trace.columns) :
    Γ ⊢[PRAAx] (w.measuredUnits S t D).measuredAddresses S t D := by
  let X := w.maps.rows
  let v := w.frame.trace.columns
  let L := decoderList (unitList : PTm 1)
  let T := w.measuredSize S t D
  have ht : Γ ⊢[PRAAx] le (length L) T :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) (le_add_right _ _))
  have ok := identity_preserves (le_of_lt (Order.lt_succ_of_le ht))
  have hl := decoder_nonempty (Γ := Γ) (unitList : PTm 1)
  have a := bounded_auxiliary (unitPackets X v) (X+v) one one X hl hr.andE₂
  have b := bounded_primary (unitPackets X v) (X+v) one one X hl hr.andE₁ hr.andE₂
  exact .andI (.andI (reflected_auxiliary_range X ok hr.andE₂ a) a)
    (.andI (reflected_primary ok hr.andE₁ hr.andE₂ b) b)

end OrbitWitness

namespace RegularWitness

variable (w : RegularWitness) (S : Inputs) (t D K : PTm 1)

theorem measured_full (orbit : Γ ⊢[PRAAx] w.orbit.orbitData S t D) :
    Γ ⊢[PRAAx] fullColumns (w.orbit.selectedW S t D) w.orbit.maps.rows
      (w.orbit.selectedRank S t D) :=
  full_columns_mul (full_of_left_inverse w.projection.span.reader_left) (w.selected_full S t D orbit)

theorem measured_places
    (ok : Γ ⊢[PRAAx] valid (data S cutoffCoordinate t w.M (level S cutoffCoordinate t D)) (var 0))
    (orbit : Γ ⊢[PRAAx] w.orbit.orbitData S t D)
    (hr : Γ ⊢[PRAAx] le one (w.orbit.selectedRank S t D) ⋏
      le (w.orbit.selectedRank S t D) w.orbit.frame.trace.columns) :
    Γ ⊢[PRAAx] ((w.orbit.measuredUnits S t D).measuredAssembly S t D K).localReadings S t D := by
  rw [OrbitWitness.measured_readings_eq]
  exact (w.orbit.measuredUnits S t D).measured_readings S t D rfl rfl rfl rfl ok
    (w.orbit.measured_units_input S t D) (w.orbit.measured_units_addresses S t D hr)
    (le_refl one) (le_trans hr.andE₁ (RationalLocalLattice.width_le (w.measured_full S t D orbit)))
    hr.andE₁ hr.andE₂

#print axioms measured_full
#print axioms measured_places

end RegularWitness
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
