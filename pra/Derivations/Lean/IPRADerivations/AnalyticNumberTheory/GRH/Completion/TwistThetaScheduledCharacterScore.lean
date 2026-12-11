import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOriginalDetectorQuadrature
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaDetectorSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaDetectorScorePrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaTruncationGrid

/-! Exact two-sequence score bound for a single character at the
selector's prime cutoff and the actual paid detector grid. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaScheduledCharacterScore

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction)
open RationalNonnegativePowers (fraction_congr)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalArithmetic (add)
open GaussianRationalSyntheticBounds (add_monotone)
open RationalFiniteFubini (rowFirst)
open TwistChoiceCount (primeBound meanConst)
open TwistChoiceSelection (parameters)
open TwistThetaAmplitudes (unitAmplitudes)
open TwistThetaDetectorFubini (markedEntries weightedEntries)
open TwistThetaDetectorSamples (gridData samplePanels harmonicWeight)
open TwistThetaDetectorGrid (panelCount meshFactor mesh_factor_positive)
open TwistThetaTruncationGrid (coefficientCutoff rootScale)
open TwistThetaDetectorSchedule (timeRoot timeCutoff time_root_positive prime_bound_in_family moment_cost_read)
open TwistThetaDetectorScorePrefix (marked_score_prefix_le)
open TwistThetaOriginalDetectorQuadrature (two_score_totals_paid)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The candidate-first sum on the actual prime cutoff, with the
coefficient cutoff and square-root mesh paid on the detector grid. -/
def scoreTotal (f detector : PTm 2) (q k h j p x z Y : PTm n) : PTm n :=
  let T := timeCutoff q k h
  let N := coefficientCutoff T
  let K := meshFactor T N
  let data := gridData N K T j p x z (rootScale T)
  rowFirst (markedEntries detector (weightedEntries (samplePanels f) harmonicWeight))
    (primeBound q k h) (panelCount K T) (pairT Y data)

theorem two_scores_at_schedule (f g detector : PTm 2) (q k h j p x x' z pᵣ a y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] le two k) (hj : Γ ⊢[PRAAx] le j one)
    (left : Γ ⊢[PRAAx] unitAmplitudes f (coefficientCutoff (timeCutoff q k h)) x)
    (right : Γ ⊢[PRAAx] unitAmplitudes g (coefficientCutoff (timeCutoff q k h)) x') :
    let T := timeCutoff q k h
    let Y := parameters q a y
    Γ ⊢[PRAAx] rationalLE
      (add (scoreTotal f detector q k h j p x z Y) (scoreTotal g detector q k h j p x' z Y))
      (fraction (meanConst k*(T*T)*timeRoot q k h) one) := by
  intro T Y
  let W := timeRoot q k h
  let N := coefficientCutoff T
  let K := meshFactor T N
  let H := rootScale T
  let D := primeBound q k h
  have hW := time_root_positive q k h hq
  have hT : Γ ⊢[PRAAx] le one T := pw_one_le hW k
  have hK := mesh_factor_positive T N hT
  have hN : Γ ⊢[PRAAx] le one N := by ipra_pos with [hT] using [N, coefficientCutoff]
  have hH : Γ ⊢[PRAAx] le one H := by ipra_pos with [hT] using [H, rootScale]
  have hD := prime_bound_in_family q k h hq (le_trans Common.one_le_two hk)
  have prefix₁ := marked_score_prefix_le f detector D (T*T) N K T j p x z Y H hD hK hT hH
  have prefix₂ := marked_score_prefix_le g detector D (T*T) N K T j p x' z Y H hD hK hT hH
  have full := two_score_totals_paid f g detector N K k W j p x x' z pᵣ q a y H hN hK hW hk hj hH left right
  have cost := congrMul (congrMul (moment_cost_read (Γ := Γ) k).eqSymm (.eqRefl (T*T))) (.eqRefl W)
  exact rationalLE_congr (.eqRefl _) (fraction_congr cost (.eqRefl one))
    (transitive (add_monotone _ _ _ _ prefix₁ prefix₂) full)

#print axioms two_scores_at_schedule

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaScheduledCharacterScore
