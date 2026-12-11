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
open TwistChoiceCount (meanConst width)
open TwistChoiceSelection (parameters)
open TwistThetaDetectorSchedule (timeRoot timeCutoff)
open TwistThetaTruncationGrid (coefficientCutoff)
open TwistThetaScheduledCharacterScore (scoreTotal scoreTotalAtCutoff two_scores_at_width)
open TwistThetaCharacterAmplitudes (characterBody mobiusCharacterBody)
open TwistThetaRetainedPrimitiveData (data thetaParity theta_parity_le_one selected_amplitudes)
open TwistThetaOrdinaryAmplitudes (plainBody mobiusBody plain_unit_amplitudes mobius_unit_amplitudes)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Use the computed primitive packet and its parity at an arbitrary detector width. -/
theorem retained_scores_at_width (detector : PTm 2) (q k W i s p z pᵣ a y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hW : Γ ⊢[PRAAx] le one W)
    (hk : Γ ⊢[PRAAx] le two k) (hi : Γ ⊢[PRAAx] lt i (count q)) :
    let T := pw (q*W) k
    let D := pw q (pred (two*k))*pw W (two*k)
    let j := thetaParity q i
    let x := data q i s
    let Y := parameters q a y
    Γ ⊢[PRAAx] rationalLE
      (add (scoreTotalAtCutoff characterBody detector D T j p x z Y)
        (scoreTotalAtCutoff mobiusCharacterBody detector D T j p x z Y))
      (fraction (meanConst k*(T*T)*(q*W)) one) := by
  intro T _D j x _Y
  ipra_rcases (selected_amplitudes q i s (coefficientCutoff T) (Common.pos_of_one_le hq) hi)
    as ⟨plain, mobius⟩
  exact two_scores_at_width characterBody mobiusCharacterBody detector q k W j p x x z pᵣ a y
    hq hW hk (theta_parity_le_one q i) plain mobius

/-- The conductor-one principal row has even theta parity at every width. -/
theorem principal_scores_at_width (detector : PTm 2) (q k W p z pᵣ a y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hW : Γ ⊢[PRAAx] le one W) (hk : Γ ⊢[PRAAx] le two k) :
    let T := pw (q*W) k
    let D := pw q (pred (two*k))*pw W (two*k)
    let Y := parameters q a y
    Γ ⊢[PRAAx] rationalLE
      (add (scoreTotalAtCutoff plainBody detector D T one p zero z Y)
        (scoreTotalAtCutoff mobiusBody detector D T one p zero z Y))
      (fraction (meanConst k*(T*T)*(q*W)) one) := by
  intro T _D _Y
  exact two_scores_at_width plainBody mobiusBody detector q k W one p zero zero z pᵣ a y
    hq hW hk (le_refl one) (plain_unit_amplitudes (coefficientCutoff T) zero)
    (mobius_unit_amplitudes (coefficientCutoff T) zero)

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
      (fraction (meanConst k*(T*T)*timeRoot q k h) one) :=
  retained_scores_at_width detector q k (width q k h) i s p z pᵣ a y
    hq (by ipra_pos using [width]) hk hi

/-- The added principal catalogue entry uses the conductor-one
character and its Möbius product, with even-character theta parity. -/
theorem principal_scores (detector : PTm 2) (q k h p z pᵣ a y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] le two k) :
    let T := timeCutoff q k h
    let Y := parameters q a y
    Γ ⊢[PRAAx] rationalLE
      (add (scoreTotal plainBody detector q k h one p zero z Y)
        (scoreTotal mobiusBody detector q k h one p zero z Y))
      (fraction (meanConst k*(T*T)*timeRoot q k h) one) :=
  principal_scores_at_width detector q k (width q k h) p z pᵣ a y hq (by ipra_pos using [width]) hk

#print axioms retained_scores_at_width
#print axioms principal_scores_at_width
#print axioms retained_scores
#print axioms principal_scores

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaScheduledPrimitiveScores
