import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexOrbitRatios
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexRegularWitness
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleRatioTests

/-! # Determinant data from the scalar and volume ratios

The basis and all three matrix multipliers are computed before the
trace tests. Certify nonvanishing on the original numerator and
denominator lists. The scalar ratio is needed for nonvanishing only
when auxiliary columns are present. -/

set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 16500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness

open_ipra
open LeanProofs.IPRA.Analysis.RationalConstantMatrix (segment)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalIndexStack (BasisExponents)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open TerminalTraceGram (Data)
open TerminalQuotientKernel (zeroAt)
open TerminalLatticeSample (fixed ratioData ratioList fieldInput liveRatio ratio_nonzero estimates independentAt comparisonAt)
open TerminalRateAccount (rates)
open TerminalRateClearing (denominator)
open private selectedParam from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexWitness

variable {Γ : List (Fm PTm 1)} (w : RegularWitness) (S : Inputs) (t D A B X Y : PTm 1)
variable (u : BasisExponents 2)

def withRatios : RegularWitness :=
  { w with
    frame := (w.orbit.withRatios A B X Y).frame
    prices := w.orbit.basisCosts S t D u
    inverseWeight := w.orbit.basisInverse }

def ratioTestsAt (places : Fm PTm 1) :=
  let o := w.orbit
  let a := (w.withRatios S t D A B X Y u).selected S t D
  let e := a.frame
  let r := o.selectedRank S t D
  let k := a.selectedRank S t D
  let rate := rates e.arch (denominator S cutoffCoordinate t w.M) e.trace.columns
  fieldInput o.profile o.frame.cut r ⋏
    (monus o.profile.columns r ≐ zero ⋎ liveRatio A B o.profile.degree) ⋏
    liveRatio X Y o.profile.degree ⋏ places ⋏
    estimates e.trace e.cut k rate e.margin e.u ⋏ lt e.i e.trace.degree ⋏
    independentAt e.trace e.cut k e.u e.i ⋏
    comparisonAt e.trace e.cut k e.margin.filling e.J e.V e.u e.i ⋏ a.rateGeometry S t D

theorem orbit_withRatios :
    (w.withRatios S t D A B X Y u).orbit = w.orbit.withRatios A B X Y := rfl

def ratioTests :=
  w.ratioTestsAt S t D A B X Y u (w.orbit.ratioTests S t D A B X Y u)

private def live (a : Data 1) (L r : PTm 1) :=
  let f := fixed a L r
  fieldInput a L r ⋏ (monus a.columns r ≐ zero ⋎ neg (zeroAt f.G a.degree)) ⋏ neg (zeroAt f.Z a.degree)

private theorem live_on_basis (a : Data 1) (L r C : PTm 1)
    (field : Γ ⊢[PRAAx] fieldInput a L r)
    (gamma : Γ ⊢[PRAAx] monus a.columns r ≐ zero ⋎ liveRatio A B a.degree)
    (volume : Γ ⊢[PRAAx] liveRatio X Y a.degree) :
    let T := ratioList a L A B X Y
    Γ ⊢[PRAAx] live ((ratioData a L).withBasis r (length T)) (a.basisCut T r C) r := by
  intro T
  have ok := ratio_nonzero a L A B X Y (segment C a.support r (pred a.degree)) r field gamma volume
  simp only [live,T,fieldInput,TerminalCorrectedGram.Data.fieldTest,TerminalCorrectedGram.Data.F,
    TerminalCorrectedGram.Data.G,TerminalCorrectedGram.Data.Z,fixed,Data.withBasis,
    Data.basisCut,ratioData] at field ok ⊢
  exact .andI field ok

private theorem live_of_ratios
    (field : Γ ⊢[PRAAx] fieldInput w.orbit.profile w.orbit.frame.cut (w.orbit.selectedRank S t D))
    (gamma : Γ ⊢[PRAAx] monus w.orbit.profile.columns (w.orbit.selectedRank S t D) ≐ zero ⋎
      liveRatio A B w.orbit.profile.degree)
    (volume : Γ ⊢[PRAAx] liveRatio X Y w.orbit.profile.degree) :
    let a := (w.withRatios S t D A B X Y u).selected S t D
    Γ ⊢[PRAAx] live a.frame.trace a.frame.cut (a.selectedRank S t D) := by
  intro a
  let o := w.orbit
  let r := o.selectedRank S t D
  let T := ratioList o.profile o.frame.cut A B X Y
  have tr : a.frame.trace = (ratioData o.profile o.frame.cut).withBasis r (length T) := rfl
  have cut : a.frame.cut = o.profile.basisCut T r (o.selectedBasis S t D) := by
    simp only [a,o,T,r,selected,prepared,orbit,withRatios,OrbitWitness.withRatios,OrbitWitness.profile,
      OrbitWitness.withBasis,OrbitWitness.selectedBasis,OrbitWitness.selectedRank,
      OrbitWitness.scheduledSteps,selectedParam,ratioData,Data.basisCut]
  have rank : a.selectedRank S t D = r := by
    simp only [a,o,r,selected,prepared,orbit,withRatios,OrbitWitness.withRatios,OrbitWitness.profile,
      OrbitWitness.withBasis,OrbitWitness.selectedRank,OrbitWitness.scheduledSteps,selectedParam,
      ratioData,Data.withBasis]
  rw [tr,cut,rank]
  exact live_on_basis A B X Y o.profile o.frame.cut r (o.selectedBasis S t D) field gamma volume

theorem determinant_of_places {places : Fm PTm 1}
    (h : Γ ⊢[PRAAx] w.ratioTestsAt S t D A B X Y u places)
    (localProof : (Γ ⊢[PRAAx] fieldInput w.orbit.profile w.orbit.frame.cut (w.orbit.selectedRank S t D)) →
      (Γ ⊢[PRAAx] places) → (Γ ⊢[PRAAx] (w.orbit.withRatios A B X Y).localBasis S t D
        (w.orbit.basisCosts S t D u) w.orbit.basisInverse)) :
    Γ ⊢[PRAAx] (w.withRatios S t D A B X Y u).determinantTests S t D := by
  dsimp only [ratioTestsAt] at h
  ipra_rcases h as ⟨field,gamma,volume,prices,est,hi,full,comp,rate⟩
  have live := w.live_of_ratios S t D A B X Y u field gamma volume
  refine .andI ?_ (.andI ?costs rate)
  case costs =>
    rw [orbit_withRatios]
    exact localProof field prices
  exact .andI live.andE₁ (.andI live.andE₂.andE₁ (.andI live.andE₂.andE₂
    (.andI est (.andI hi (.andI full comp)))))

theorem determinant_of_ratios
    (h : Γ ⊢[PRAAx] w.ratioTests S t D A B X Y u) :
    Γ ⊢[PRAAx] (w.withRatios S t D A B X Y u).determinantTests S t D :=
  w.determinant_of_places S t D A B X Y u h (w.orbit.localBasis_of_ratios S t D A B X Y u)

#print axioms determinant_of_places
#print axioms determinant_of_ratios

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness
