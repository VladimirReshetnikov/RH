import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexBasisExponents
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexRegularRatios

/-! # Determinant tests from computed packet exponents

The selected trace tables determine the weights at each exceptional prime.
Only signed budget comparisons and the two local quotient prices are needed
to pay for the packet and basis changes. -/

set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 16500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalIndexStack (BasisExponents)
open TerminalIndexStack.ThetaCosts (atExceptions)

variable {Γ : List (Fm PTm 1)}

namespace OrbitWitness

variable (w : OrbitWitness) (S : Inputs) (t D A B X Y : PTm 1)

def packetExponents : BasisExponents 2 :=
  BasisExponents.computed w.profile w.frame.cut A B X Y (w.selectedRank S t D)
    (w.selectedBasis S t D) (var 0) (var 1)

def signedTests :=
  w.atRatios S t D A B X Y (BasisExponents.signedTests w.profile w.frame.cut A B X Y
    (w.selectedRank S t D) (w.selectedBasis S t D) w.src.tests.target (var 0) (var 1)
    (w.basisAllowance S t D))

theorem ratio_of_signed (h : Γ ⊢[PRAAx] w.signedTests S t D A B X Y) :
    Γ ⊢[PRAAx] w.ratioTests S t D A B X Y (w.packetExponents S t D A B X Y) := by
  unfold ratioTests atRatios atExceptions
  ipra_enter [hi,hp,bad]
  exact BasisExponents.tests_of_signed w.profile w.frame.cut A B X Y (w.selectedRank S t D)
    (w.selectedBasis S t D) w.src.tests.target hp (((h.allOpen.wk.wk.wk.impE hi).impE hp).impE bad)

#print axioms ratio_of_signed

end OrbitWitness

namespace RegularWitness

variable (w : RegularWitness) (S : Inputs) (t D A B X Y : PTm 1)

def computedRatios :=
  w.withRatios S t D A B X Y (w.orbit.packetExponents S t D A B X Y)

def signedTests :=
  w.ratioTestsAt S t D A B X Y (w.orbit.packetExponents S t D A B X Y)
    (w.orbit.signedTests S t D A B X Y)

theorem determinant_of_signed (h : Γ ⊢[PRAAx] w.signedTests S t D A B X Y) :
    Γ ⊢[PRAAx] (w.computedRatios S t D A B X Y).determinantTests S t D := by
  let u := w.orbit.packetExponents S t D A B X Y
  apply w.determinant_of_places S t D A B X Y u h
  intro field prices
  exact w.orbit.localBasis_of_ratios S t D A B X Y u field
    (w.orbit.ratio_of_signed S t D A B X Y prices)

#print axioms determinant_of_signed

end RegularWitness

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
