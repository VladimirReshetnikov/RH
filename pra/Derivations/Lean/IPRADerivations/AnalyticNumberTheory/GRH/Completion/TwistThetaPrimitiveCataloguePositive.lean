import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPrimitiveCatalogueEntries
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaDetectorScorePrefix
import IPRADerivations.Core.EvalTactics

/-! Every literal scheduled character score is nonnegative, so the
catalogue threshold bounds each constituent on an unmarked candidate. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPrimitiveCataloguePositive

open_ipra
open LeanProofs.IPRA.Analysis
open RationalConvexSecants (nonnegative)
open RationalArgmin (rationalLE_congr)
open GaussianRationalSyntheticBounds (natCode_add natCode_congr add_monotone)
open TwistThetaDetectorSchedule (timeCutoff time_root_positive)
open TwistThetaTruncationGrid (coefficientCutoff rootScale)
open TwistThetaDetectorGrid (meshFactor mesh_factor_positive panelCount)
open TwistThetaDetectorScorePrefix (score_row_nonnegative)
open TwistThetaPrimitiveCatalogueEntries (scores catalogueData chartAtTime scoreAt pairedScore
  retained_entry principal_entry scoresAtTime catalogueDataAtTime retained_entry_at_time principal_entry_at_time)
open TwistThetaDetectorSamples (samplePanels harmonicWeight gridData)
open TwistThetaDetectorFubini (weightedEntries)
open RationalFiniteFubini (row)
open TwistThetaCharacterAmplitudes (characterBody mobiusCharacterBody)
open TwistThetaOrdinaryAmplitudes (plainBody mobiusBody)
open TwistThetaRetainedPrimitiveData (thetaParity)
open GeneratedExponentTables (count)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem score_nonnegative (f : PTm 2) (i T j p x z : PTm n)
    (hT : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] nonnegative (scoreAt f i (chartAtTime T j p x z)) := by
  let N := coefficientCutoff T
  let K := meshFactor T N
  let H := rootScale T
  have hK := mesh_factor_positive T N hT
  have hH : Γ ⊢[PRAAx] le one H := by ipra_pos with [hT] using [H, rootScale]
  have read : Γ ⊢[PRAAx] scoreAt f i (chartAtTime T j p x z) ≐
      row (weightedEntries (samplePanels f) harmonicWeight) i (panelCount K T) (gridData N K T j p x z H) := by
    let P := panelCount K T
    let d := gridData N K T j p x z H
    let values := weightedEntries (samplePanels f) harmonicWeight
    change Γ ⊢[PRAAx] row values i (fstT (pairT P d)) (sndT (pairT P d)) ≐ row values i P d
    ipra_pair_simp
  exact rationalLE_congr (.eqRefl _) read.eqSymm
    (score_row_nonnegative f i (panelCount K T) N K T j p x z H hK hT hH)

private theorem pair_nonnegative (f g : PTm 2) (i T j p x z : PTm n)
    (hT : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] nonnegative (pairedScore f g i (chartAtTime T j p x z)) := by
  have zeroRead := (natCode_add (Γ := Γ) zero zero).eqTrans (natCode_congr (zero_add zero))
  exact rationalLE_congr zeroRead (.eqRefl _)
    (add_monotone _ _ _ _ (score_nonnegative f i T j p x z hT) (score_nonnegative g i T j p x z hT))

theorem entry_nonnegative (i o q k h s p z : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (ho : Γ ⊢[PRAAx] lt o (succ (count q))) :
    Γ ⊢[PRAAx] nonnegative (inst3 scores i o (catalogueData q k h s p z)) := by
  let T := timeCutoff q k h
  have hT : Γ ⊢[PRAAx] le one T := pw_one_le (time_root_positive q k h hq) k
  ipra_cases (Order.lt_succ_cases ho) as [retained, principal] with [hT]
  · exact rationalLE_congr (.eqRefl _) (retained_entry i o q k h s p z retained).eqSymm
      (pair_nonnegative characterBody mobiusCharacterBody i T (thetaParity q o) p
        (TwistThetaRetainedPrimitiveData.data q o s) z hT)
  · exact rationalLE_congr (.eqRefl _) (principal_entry i o q k h s p z principal).eqSymm
      (pair_nonnegative plainBody mobiusBody i T one p zero z hT)

theorem entry_nonnegative_at_time (i o q T s p z : PTm n) (hT : Γ ⊢[PRAAx] le one T)
    (ho : Γ ⊢[PRAAx] lt o (succ (count q))) :
    Γ ⊢[PRAAx] nonnegative (inst3 scoresAtTime i o (catalogueDataAtTime q T s p z)) := by
  ipra_cases (Order.lt_succ_cases ho) as [retained, principal] with [hT]
  · exact rationalLE_congr (.eqRefl _) (retained_entry_at_time i o q T s p z retained).eqSymm
      (pair_nonnegative characterBody mobiusCharacterBody i T (thetaParity q o) p
        (TwistThetaRetainedPrimitiveData.data q o s) z hT)
  · exact rationalLE_congr (.eqRefl _) (principal_entry_at_time i o q T s p z principal).eqSymm
      (pair_nonnegative plainBody mobiusBody i T one p zero z hT)

#print axioms entry_nonnegative_at_time
#print axioms entry_nonnegative

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPrimitiveCataloguePositive
