import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexFixedSide

/-! # Price the fixed table from its class templates

The support costs are computed before attaching the basis to the
individual templates. Neither the root mesh nor the logarithm order
enters these estimates. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length stores_right)
open private OrbitWitness.selectedParam from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexWitness
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalLatticeSample (originTests origin_at_zero origin_of_basis)
open TerminalRateAccount (Radii)

variable {Γ : List (Fm PTm 1)} (w : RegularWitness) (S : Inputs) (t D : PTm 1)
variable (b : Radii) (R W : PTm 1)

def linearSeed :=
  ((w.withLinearField.mirrorSeed S t D (w.linearMap S t D)).uniformRatios S t D).orbit

def fixedPacketTests :=
  let a := w.linearSeed S t D
  let v := w.linearBasis S t D
  let e := v.frame
  let m := { e.margin with selected := b.selected, short := b.short }
  originTests a.profile e.cut (v.selectedRank S t D) (a.selectedBasis S t D) zero R W m

theorem fixed_of_packets (hb : Γ ⊢[PRAAx] le one w.frame.trace.rows)
    (hr : Γ ⊢[PRAAx] le (w.orbit.selectedRank S t D) w.orbit.frame.trace.columns)
    (h : Γ ⊢[PRAAx] w.fixedPacketTests S t D b R W) :
    Γ ⊢[PRAAx] w.fixedSide S t D b := by
  let a := w.linearSeed S t D
  let v := w.linearBasis S t D
  let e := v.frame
  let r := v.selectedRank S t D
  let m := { e.margin with selected := b.selected, short := b.short }
  refine (origin_at_zero e.trace e.cut r zero m rfl).mp ?_
  have eq : r = a.selectedRank S t D := by
    simp only [r,v,a,linearBasis,linearSeed,OrbitWitness.withBasis,OrbitWitness.selectedRank,
      OrbitWitness.scheduledSteps,OrbitWitness.selectedParam,TerminalTraceGram.Data.withBasis,OrbitWitness.profile]
  have rank : Γ ⊢[PRAAx] le r a.profile.columns := by
    simpa only [r,v,a,linearBasis,linearSeed,OrbitWitness.withBasis,OrbitWitness.selectedRank,
      OrbitWitness.scheduledSteps,OrbitWitness.selectedParam,TerminalTraceGram.Data.withBasis,OrbitWitness.profile,uniformRatios,computedRatios,withRatios,
      OrbitWitness.withRatios,OrbitWitness.profile,orbit,withLinearField,mirrorSeed,
      TerminalLatticeSample.linearField,TerminalLatticeSample.ratioData] using hr
  dsimp only [fixedPacketTests] at h
  change Γ ⊢[PRAAx] originTests a.profile e.cut r (a.selectedBasis S t D) zero R W m at h
  rw [eq] at rank h ⊢
  exact origin_of_basis a.profile e.cut (a.selectedRank S t D) (length a.frame.cut)
    (a.selectedBasis S t D) zero R W m rfl hb rank (stores_right a.frame.cut _) h

#print axioms fixed_of_packets

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness
