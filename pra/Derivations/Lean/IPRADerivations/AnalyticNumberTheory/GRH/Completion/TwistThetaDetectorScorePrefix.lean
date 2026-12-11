import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaDetectorSamples
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaDetectorGrid
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalNonnegativeFiniteSums

/-! Restrict the detector score to the scheduled prime prefix while
retaining the original candidate masks and all of their time samples. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaDetectorScorePrefix

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction fraction_order)
open GaussianRationalSyntheticBounds (natCode_order)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalConvexSecants (nonnegative)
open RationalFiniteCauchySchwarz (nonnegativeRows)
open RationalNonnegativeFiniteSums (sum_nonnegative prefix_le product_nonnegative)
open RationalFiniteFubini (row rowFirst rowSumBody row_sum_at)
open TwistChoiceSelection (markedBody)
open TwistThetaDetectorFubini (markedEntries weightedEntries marked_entry_at weighted_entry_at)
open TwistThetaDetectorGrid (panelCount subst_panelCount)
open TwistThetaDetectorSamples (gridData subst_gridData harmonicWeight harmonic_weight_at samplePanels sample_panel_at)
open TwistThetaMarkedEnvelope (row_bracket)
open TwistThetaOriginalCoefficients (originalBody originalData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem weighted_entry_nonnegative (f : PTm 2) (i t N K T j p x z H : PTm n)
    (hK : Γ ⊢[PRAAx] le one K) (hT : Γ ⊢[PRAAx] le one T) (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] nonnegative (inst3 (weightedEntries (samplePanels f) harmonicWeight) i t
      (gridData N K T j p x z H)) := by
  let d := gridData N K T j p x z H
  let U := K+t
  let V := T*K
  have hU : Γ ⊢[PRAAx] le one U := le_trans hK (le_add_right K t)
  have hV : Γ ⊢[PRAAx] le one V := Common.one_le_mul T K hT hK
  have weight : Γ ⊢[PRAAx] nonnegative (fraction one U) :=
    fraction_order zero one one U (le_refl one) hU (le_congr (mul_zero U).eqSymm (.eqRefl _) (zero_le _))
  have sample := (row_bracket (originalBody f) N U V i (originalData U V j p x z) H hV hH).andE₁
  have value := RationalAlgebra.multiply_congr (harmonic_weight_at (Γ := Γ) t N K T j p x z H)
    (sample_panel_at f i t N K T j p x z H)
  rw [weighted_entry_at]
  exact rationalLE_congr (.eqRefl _) value.eqSymm (product_nonnegative _ _ weight sample)

private theorem row_nonnegative (g : PTm 3) (i P x : PTm n)
    (entries : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift P) ⟶
      nonnegative (inst3 g (Syn.shift i) (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] nonnegative (row g i P x) := by
  apply sum_nonnegative
  unfold nonnegativeRows
  ipra_enter [hi] using [subst_pairT]
  let Δ := lt (var 0) (Syn.shift P) :: Γ.map Fm.shift
  have seen := GaussianRationalFubini.row_entry (Γ := Δ) g (Syn.shift i) (var 0) (Syn.shift x)
  simpa only [GaussianRationalFubini.row_body_at, nonnegative, Δ, Syn.shift] using
    rationalLE_congr (.eqRefl _) seen.eqSymm (Prf.impE entries.allOpen.wk hi)

/-- Every unmasked sampled candidate score is a nonnegative rational. -/
theorem score_row_nonnegative (f : PTm 2) (i P N K T j p x z H : PTm n)
    (hK : Γ ⊢[PRAAx] le one K) (hT : Γ ⊢[PRAAx] le one T) (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] nonnegative (row (weightedEntries (samplePanels f) harmonicWeight) i P
      (gridData N K T j p x z H)) := by
  apply row_nonnegative
  ipra_enter [_hi] with [hK, hT, hH] using [subst_gridData]
  simpa only [weighted_entry_at, Syn.shift] using
    weighted_entry_nonnegative f (Syn.shift i) (var 0) (Syn.shift N) (Syn.shift K) (Syn.shift T)
      (Syn.shift j) (Syn.shift p) (Syn.shift x) (Syn.shift z) (Syn.shift H) hK hT hH

private theorem marked_row_nonnegative (f detector : PTm 2) (i P N K T j p x z y H : PTm n)
    (hK : Γ ⊢[PRAAx] le one K) (hT : Γ ⊢[PRAAx] le one T) (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] nonnegative (row (markedEntries detector (weightedEntries (samplePanels f) harmonicWeight)) i P
      (pairT y (gridData N K T j p x z H))) := by
  apply row_nonnegative
  ipra_enter [_hi] with [hK, hT, hH] using [subst_gridData, subst_pairT]
  let Δ := lt (var 0) (Syn.shift P) :: Γ.map Fm.shift
  let i' := Syn.shift i
  let y' := Syn.shift y
  let w := weightedEntries (samplePanels f) harmonicWeight
  let d := gridData (Syn.shift N) (Syn.shift K) (Syn.shift T) (Syn.shift j) (Syn.shift p)
    (Syn.shift x) (Syn.shift z) (Syn.shift H)
  let b := inst2 (markedBody detector) (succ i') y'
  have code := marked_entry_at (Γ := Δ) detector w i' (var 0) y' d
  have base := weighted_entry_nonnegative f i' (var 0) (Syn.shift N) (Syn.shift K) (Syn.shift T)
    (Syn.shift j) (Syn.shift p) (Syn.shift x) (Syn.shift z) (Syn.shift H) hK hT hH
  have mark := natCode_order (Γ := Δ) zero b (zero_le _)
  exact rationalLE_congr (.eqRefl _) code.eqSymm (product_nonnegative _ _ mark base)

/-- The literal sampled score total at D is at most the one at X.
Use X = T*T to compare with the full detector quadrature budget. -/
theorem marked_score_prefix_le (f detector : PTm 2) (D X N K T j p x z y H : PTm n)
    (hD : Γ ⊢[PRAAx] le D X) (hK : Γ ⊢[PRAAx] le one K)
    (hT : Γ ⊢[PRAAx] le one T) (hH : Γ ⊢[PRAAx] le one H) :
    let A := markedEntries detector (weightedEntries (samplePanels f) harmonicWeight)
    let P := panelCount K T
    let d := pairT y (gridData N K T j p x z H)
    Γ ⊢[PRAAx] rationalLE (rowFirst A D P d) (rowFirst A X P d) := by
  intro A P d
  apply prefix_le _ _ _ _ hD
  unfold nonnegativeRows
  ipra_enter [_hi] with [hK, hT, hH] using [P, d, subst_panelCount, subst_gridData, subst_pairT]
  let Δ := lt (var 0) (Syn.shift X) :: Γ.map Fm.shift
  let P' := panelCount (Syn.shift K) (Syn.shift T)
  let d' := pairT (Syn.shift y) (gridData (Syn.shift N) (Syn.shift K) (Syn.shift T) (Syn.shift j)
    (Syn.shift p) (Syn.shift x) (Syn.shift z) (Syn.shift H))
  have read := row_sum_at (Γ := Δ) A (var 0) P' d'
  have positive := marked_row_nonnegative f detector (var 0) P' (Syn.shift N) (Syn.shift K) (Syn.shift T)
    (Syn.shift j) (Syn.shift p) (Syn.shift x) (Syn.shift z) (Syn.shift y) (Syn.shift H) hK hT hH
  exact rationalLE_congr (.eqRefl _) read.eqSymm positive

#print axioms score_row_nonnegative
#print axioms marked_score_prefix_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaDetectorScorePrefix
