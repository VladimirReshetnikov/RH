import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionMassSupply
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionCandidateCap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaSupplyCutoff

/-! Strict reciprocal mass at an explicit cutoff for the literal ordinary
RH detector candidates. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionReciprocalSupply

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArgmin (rationalLE)
open GaussianEuclideanDistanceName (fraction)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (count)
open OrdinaryInvolutionLogEulerRows (modulus residue)
open OrdinaryInvolutionMassSupply (classMass denominator weightClock primeCutoff class_mass_exceeds)
open OrdinaryInvolutionCandidateCap (class_bounded_of_candidate_cap)
open TwistChoiceSelection (parameters candidateBit candidateBody markedBody chosen)
open TwistThetaReciprocalChoice (reciprocalMass choose_of_reciprocal_budget)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The output cutoff is independent of the detector's additional data. -/
def candidateCutoff (A : PTm n) := primeCutoff (succ (count modulus)*A)

theorem candidate_mass_exceeds (A x : PTm n) :
    Γ ⊢[PRAAx] neg (rationalLE (reciprocalMass candidateBody (candidateCutoff A) (parameters modulus residue x))
      (fraction A one)) := by
  ipra_enter [cap]
  let Δ := rationalLE (reciprocalMass candidateBody (candidateCutoff A) (parameters modulus residue x))
    (fraction A one) :: Γ
  let C : PTm n := succ (count modulus)*A
  let B := denominator C
  have hB : Δ ⊢[PRAAx] le one B := by dsimp only [B, denominator]; ipra_le!
  have classCap := class_bounded_of_candidate_cap (candidateCutoff A) (weightClock C) (B+one) B x A
    hB (le_add_right B one) cap
  exact (class_mass_exceeds (Γ := Γ) C).wk.impE classCap

/-- This many detector annuli cover the explicit Euler cutoff. -/
def detectorHeight (A : PTm n) := binaryLength (candidateCutoff A)

def detectorLimit (A k W : PTm n) :=
  TwistThetaExcludedMassDyadic.cutoff (TwistThetaWidthAnnulus.primeCutoff modulus k W) (two*k) (detectorHeight A)

/-- A paid detector that runs through the computed annuli finds an
unmarked candidate in the fixed ordinary RH progression. -/
theorem choose_with_ordinary_supply (test : PTm 2) (A k W x : PTm n)
    (hk : Γ ⊢[PRAAx] le one k) (hW : Γ ⊢[PRAAx] le one W)
    (budget : Γ ⊢[PRAAx] rationalLE (reciprocalMass (markedBody test) (detectorLimit A k W)
      (parameters modulus residue x)) (fraction A one)) :
    let y := parameters modulus residue x
    let d := chosen test (detectorLimit A k W) y
    Γ ⊢[PRAAx] le d (detectorLimit A k W) ⋏ (candidateBit d y ≐ one) ⋏ (inst2 test d y ≐ zero) := by
  have hq : Γ ⊢[PRAAx] le one (modulus : PTm n) := by unfold modulus; ipra_le!
  have supply := TwistThetaSupplyCutoff.supply_at_detector_cutoff modulus k W (detectorHeight A)
    (candidateCutoff A) (parameters modulus residue x) (fraction A one) hq hk hW
    (binary_length_correct (candidateCutoff A)).andE₁ (candidate_mass_exceeds A x)
  exact choose_of_reciprocal_budget test (detectorLimit A k W) (parameters modulus residue x)
    (fraction A one) supply budget

#print axioms candidate_mass_exceeds
#print axioms choose_with_ordinary_supply

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionReciprocalSupply
