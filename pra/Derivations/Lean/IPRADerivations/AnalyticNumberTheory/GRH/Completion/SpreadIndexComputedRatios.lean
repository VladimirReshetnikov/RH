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
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalIndexStack (BasisExponents)
open TerminalIndexStack.ThetaCosts (atExceptions)
open TerminalLatticeSample (fieldInput liveRatio estimates independentAt comparisonAt)
open TerminalRateAccount (rates)
open TerminalRateClearing (denominator)

variable {Γ : List (Fm PTm 1)}

namespace OrbitWitness

variable (w : OrbitWitness) (S : Inputs) (t D A B X Y : PTm 1)

def packetExponents : BasisExponents 2 :=
  BasisExponents.computed w.profile w.frame.cut A B X Y (w.selectedRank S t D)
    (w.selectedBasis S t D) (var 0) (var 1)

def signedTests :=
  let e := ((w.withRatios A B X Y).withBasis S t D).frame
  let r := w.selectedRank S t D
  let s := data S cutoffCoordinate t w.M (level S cutoffCoordinate t D)
  atExceptions e.trace e.cut r s e.power (w.scheduledSteps S t D) w.maps.width w.maps.width
    e.gamma e.volume (BasisExponents.signedTests w.profile w.frame.cut A B X Y r
      (w.selectedBasis S t D) w.src.tests.target (var 0) (var 1) (w.basisAllowance S t D))

theorem ratio_of_signed (h : Γ ⊢[PRAAx] w.signedTests S t D A B X Y) :
    Γ ⊢[PRAAx] w.ratioTests S t D A B X Y (w.packetExponents S t D A B X Y) := by
  unfold ratioTests atExceptions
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
  let o := w.orbit
  let a := (w.computedRatios S t D A B X Y).selected S t D
  let e := a.frame
  let r := o.selectedRank S t D
  let k := a.selectedRank S t D
  let rate := rates e.arch (denominator S cutoffCoordinate t w.M) e.trace.columns
  fieldInput o.profile o.frame.cut r ⋏
    (monus o.profile.columns r ≐ zero ⋎ liveRatio A B o.profile.degree) ⋏
    liveRatio X Y o.profile.degree ⋏ o.signedTests S t D A B X Y ⋏
    estimates e.trace e.cut k rate e.margin e.u ⋏ lt e.i e.trace.degree ⋏
    independentAt e.trace e.cut k e.u e.i ⋏
    comparisonAt e.trace e.cut k e.margin.filling e.J e.V e.u e.i ⋏ a.rateGeometry S t D

theorem determinant_of_signed (h : Γ ⊢[PRAAx] w.signedTests S t D A B X Y) :
    Γ ⊢[PRAAx] (w.computedRatios S t D A B X Y).determinantTests S t D := by
  dsimp only [signedTests] at h
  ipra_rcases h as ⟨field,gamma,volume,prices,arch⟩
  apply w.determinant_of_ratios S t D A B X Y (w.orbit.packetExponents S t D A B X Y)
  exact .andI field (.andI gamma (.andI volume
    (.andI (w.orbit.ratio_of_signed S t D A B X Y prices) arch)))

#print axioms determinant_of_signed

end RegularWitness

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
