import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPrimitiveCatalogueEntries
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaDetectorScorePrefix

/-! Every literal scheduled character score is nonnegative, so the
catalogue threshold bounds each constituent on an unmarked candidate. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPrimitiveCataloguePositive

open_ipra
open LeanProofs.IPRA.Analysis
open RationalConvexSecants (nonnegative)
open RationalArgmin (rationalLE_congr)
open GaussianRationalSyntheticBounds (natCode_add natCode_congr add_monotone)
open TwistThetaDetectorSchedule (timeRoot timeCutoff time_root_positive)
open TwistThetaTruncationGrid (coefficientCutoff rootScale)
open TwistThetaDetectorGrid (meshFactor mesh_factor_positive panelCount)
open TwistThetaDetectorScorePrefix (score_row_nonnegative)
open TwistThetaPrimitiveCatalogueEntries (scores catalogueData chart scoreAt pairedScore retainedChart
  principalChart score_at_chart retained_entry principal_entry)
open TwistThetaCharacterAmplitudes (characterBody mobiusCharacterBody)
open TwistThetaOrdinaryAmplitudes (plainBody mobiusBody)
open TwistThetaRetainedPrimitiveData (thetaParity)
open GeneratedExponentTables (count)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem score_nonnegative (f : PTm 2) (i q k h j p x z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] nonnegative (scoreAt f i (chart q k h j p x z)) := by
  let T := timeCutoff q k h
  let N := coefficientCutoff T
  let K := meshFactor T N
  let H := rootScale T
  have hT : Γ ⊢[PRAAx] le one T := pw_one_le (time_root_positive q k h hq) k
  have hK := mesh_factor_positive T N hT
  have hH : Γ ⊢[PRAAx] le one H := by ipra_pos with [hT] using [H, rootScale]
  exact rationalLE_congr (.eqRefl _) (score_at_chart f i q k h j p x z).eqSymm
    (score_row_nonnegative f i (panelCount K T) N K T j p x z H hK hT hH)

private theorem pair_nonnegative (f g : PTm 2) (i q k h j p x z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] nonnegative (pairedScore f g i (chart q k h j p x z)) := by
  have zeroRead := (natCode_add (Γ := Γ) zero zero).eqTrans (natCode_congr (zero_add zero))
  exact rationalLE_congr zeroRead (.eqRefl _)
    (add_monotone _ _ _ _ (score_nonnegative f i q k h j p x z hq) (score_nonnegative g i q k h j p x z hq))

theorem entry_nonnegative (i o q k h s p z : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (ho : Γ ⊢[PRAAx] lt o (succ (count q))) :
    Γ ⊢[PRAAx] nonnegative (inst3 scores i o (catalogueData q k h s p z)) := by
  ipra_cases (Order.lt_succ_cases ho) as [retained, principal] with [hq]
  · exact rationalLE_congr (.eqRefl _) (retained_entry i o q k h s p z retained).eqSymm
      (pair_nonnegative characterBody mobiusCharacterBody i q k h (thetaParity q o) p
        (TwistThetaRetainedPrimitiveData.data q o s) z hq)
  · exact rationalLE_congr (.eqRefl _) (principal_entry i o q k h s p z principal).eqSymm
      (pair_nonnegative plainBody mobiusBody i q k h one p zero z hq)

#print axioms entry_nonnegative

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPrimitiveCataloguePositive
