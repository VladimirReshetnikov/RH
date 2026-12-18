import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexLinearGram
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexLinearRadii

/-! The degree-one coefficient table can be fixed before choosing
the two radii, the logarithm order and the observation mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness

open_ipra
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalLatticeSample (independentAt linearDenominator linear_gram_floor)
open TerminalRateAccount (Radii)
open private OrbitWitness.selectedParam from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexWitness

variable {Γ : List (Fm PTm 1)} (w : RegularWitness) (S : Inputs) (t D : PTm 1)

def linearBasis :=
  ((w.withLinearField.mirrorSeed S t D (w.linearMap S t D)).uniformRatios S t D).orbit.withBasis S t D

def linearBound :=
  let a := w.linearBasis S t D
  linearDenominator a.frame.trace a.frame.cut (a.selectedRank S t D)

def linearRank :=
  let a := w.linearBasis S t D
  let e := a.frame
  le one e.trace.rows ⋏ le one e.trace.coordinates ⋏
    independentAt e.trace e.cut (a.selectedRank S t D) zero zero

theorem linear_selection (b : Radii) (K U : PTm 1) :
    let a := w.linearBasis S t D
    let v := ((w.withRadii S t b K).linearFrame S t D U).quotedSelection S t D K
    v.frame.trace = a.frame.trace ∧ v.frame.cut = a.frame.cut ∧
      v.selectedRank S t D = a.selectedRank S t D := by
  intro a v
  simp only [a,v,linearBasis,withRadii,linearFrame,withLinearField,linearMap,withMirror,mirrorSize,
    mirrorSeed,withGramHeight,quotedSelection,uniformQuote,uniformRatios,selected,prepared,
    computedRatios,withRatios,orbit,OrbitWitness.withBasis,OrbitWitness.profile,
    OrbitWitness.withRatios,OrbitWitness.selectedRank,OrbitWitness.scheduledSteps,
    OrbitWitness.selectedParam,OrbitWitness.selectedBasis,OrbitWitness.auxiliaryNumerator,
    OrbitWitness.unitDenominator,OrbitWitness.uniformNumerator,OrbitWitness.basisAllowance,
    OrbitWitness.readerPrice,OrbitWitness.horizon,TerminalLatticeSample.mirrorTrace,
    TerminalTraceGram.Data.withBasis,TerminalLatticeSample.ratioData,and_self]

theorem checks_of_rank (b : Radii) (K : PTm 1) (h : Γ ⊢[PRAAx] w.linearRank S t D) :
    Γ ⊢[PRAAx] (w.withRadii S t b K).linearChecks S t D K (w.linearBound S t D) := by
  let a := w.linearBasis S t D
  obtain ⟨trace,cut,rank⟩ := w.linear_selection S t D b K (w.linearBound S t D)
  dsimp only [linearChecks]
  rw [trace,cut,rank]
  exact .andI h.andE₁ (.andI h.andE₂.andE₁
    (linear_gram_floor a.frame.trace a.frame.cut (a.selectedRank S t D) _ rfl h.andE₂.andE₂))

#print axioms linear_selection
#print axioms checks_of_rank

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness
