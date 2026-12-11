import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaScheduledCharacterScore
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedPrimitiveData

/-! Instantiate the scheduled theta score bounds at the computed
primitive inducing packet and the primitive principal character. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaScheduledPrimitiveScores

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction)
open RationalArgmin (rationalLE)
open RationalArithmetic (add)
open GeneratedExponentTables (count)
open TwistChoiceCount (meanConst)
open TwistChoiceSelection (parameters)
open TwistThetaDetectorSchedule (timeRoot timeCutoff)
open TwistThetaTruncationGrid (coefficientCutoff)
open TwistThetaScheduledCharacterScore (scoreTotal two_scores_at_schedule)
open TwistThetaCharacterAmplitudes (characterBody mobiusCharacterBody)
open TwistThetaRetainedPrimitiveData (data thetaParity theta_parity_le_one selected_amplitudes)
open TwistThetaOrdinaryAmplitudes (plainBody mobiusBody plain_unit_amplitudes mobius_unit_amplitudes)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Use the computed primitive packet, its paid phase clock, and the
parity of that same primitive character. -/
theorem retained_scores (detector : PTm 2) (q k h i s p z pᵣ a y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] le two k) (hi : Γ ⊢[PRAAx] lt i (count q)) :
    let T := timeCutoff q k h
    let j := thetaParity q i
    let x := data q i s
    let Y := parameters q a y
    Γ ⊢[PRAAx] rationalLE
      (add (scoreTotal characterBody detector q k h j p x z Y)
        (scoreTotal mobiusCharacterBody detector q k h j p x z Y))
      (fraction (meanConst k*(T*T)*timeRoot q k h) one) := by
  intro T j x Y
  ipra_rcases (selected_amplitudes q i s (coefficientCutoff T) (Common.pos_of_one_le hq) hi)
    as ⟨plain, mobius⟩
  exact two_scores_at_schedule characterBody mobiusCharacterBody detector q k h j p x x z pᵣ a y
    hq hk (theta_parity_le_one q i) plain mobius

/-- The added principal catalogue entry uses the conductor-one
character and its Möbius product, with even-character theta parity. -/
theorem principal_scores (detector : PTm 2) (q k h p z pᵣ a y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] le two k) :
    let T := timeCutoff q k h
    let Y := parameters q a y
    Γ ⊢[PRAAx] rationalLE
      (add (scoreTotal plainBody detector q k h one p zero z Y)
        (scoreTotal mobiusBody detector q k h one p zero z Y))
      (fraction (meanConst k*(T*T)*timeRoot q k h) one) := by
  intro T Y
  exact two_scores_at_schedule plainBody mobiusBody detector q k h one p zero zero z pᵣ a y
    hq hk (le_refl one) (plain_unit_amplitudes (coefficientCutoff T) zero)
    (mobius_unit_amplitudes (coefficientCutoff T) zero)

#print axioms retained_scores
#print axioms principal_scores

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaScheduledPrimitiveScores
