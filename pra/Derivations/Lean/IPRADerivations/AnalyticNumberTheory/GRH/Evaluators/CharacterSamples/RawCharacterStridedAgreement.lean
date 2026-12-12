import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterGrowingWeightName
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterStridedName
import IPRADerivations.Analysis.Names.Rates.GaussianNamedDiagonalRate
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics

/-! # Agreement of the original and strided raw names on their overlap -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterStridedAgreement

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexQuarticDyadicTail (dyadic dyadic_monotone)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianNameEquivalence (crossEquivalent)
open GaussianNamedDiagonalRate (diagonalRate cross_of_diagonal_rate)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_den distance_symmetric distance_triangle_same)
open GaussianRationalMetric (distanceBounded)
open RawCharacterWeightPrecision (cofinalWeightSample cofinalWeightCost growing_weight_cauchy)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem old_sample_index (q ordinal a b tpos tneg den : PTm n) {s t : PTm n}
    (e : Γ ⊢[PRAAx] s ≐ t) :
    Γ ⊢[PRAAx] cofinalWeightSample s q ordinal a b tpos tneg den ≐
      cofinalWeightSample t q ordinal a b tpos tneg den := by
  ipra_congr (cofinalWeightSample (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
    with [e,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _]

theorem same_precision (s q ordinal a b tpos tneg den R stride : PTm n)
    (h : Γ ⊢[PRAAx] RawCharacterCauchyName.source q ordinal a b tpos tneg den R)
    (hs : Γ ⊢[PRAAx] le one stride) :
    Γ ⊢[PRAAx] distanceBounded
      (ap2 RawCharacterGrowingWeightName.nameF s (RawCharacterGrowingWeightName.data q ordinal a b tpos tneg den R))
      (ap2 RawCharacterStridedName.nameF s (RawCharacterStridedName.data q ordinal a b tpos tneg den R stride))
      (two*cofinalWeightCost q R) (unit s) := by
  let r := s+R
  let U := RawCharacterGrowingWeightName.stage s q R
  let V := RawCharacterStridedName.stage s q R stride
  dsimp only [RawCharacterCauchyName.source] at h
  ipra_rcases h as ⟨h1, h2, h3, h4, h5, h6⟩
  have hV : Γ ⊢[PRAAx] le r (stride*V) :=
    by ipra_le! using [r, V, RawCharacterStridedName.stage, RawCharacterStridedName.reserve]
  have hStart : Γ ⊢[PRAAx] le R (q*dyadic r) :=
    le_trans (RawCharacterCofinalTail.cutoff_cofinal q R h1)
      (mul_le_mul_left q (dyadic_monotone (le_add_left R s)))
  have to_base (t : PTm n) (ht : Γ ⊢[PRAAx] le r t) :
      Γ ⊢[PRAAx] distanceBounded (cofinalWeightSample t q ordinal a b tpos tneg den)
        (cofinalWeightSample r q ordinal a b tpos tneg den) (cofinalWeightCost q R) (unit r) :=
    distance_congr (old_sample_index q ordinal a b tpos tneg den (eq_add_of_le ht).eqSymm)
      (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (growing_weight_cauchy r (monus t r) q ordinal a b tpos tneg den R h1 h2 h3 h4 h5 h6 hStart)
  exact distance_congr
    (RawCharacterGrowingWeightName.sample_at s q ordinal a b tpos tneg den R).eqSymm
    (RawCharacterStridedName.sample_at s q ordinal a b tpos tneg den R stride).eqSymm (by ipra_ring) (.eqRefl _)
    (distance_radius_mono_den (unit_positive s) (GaussianExponentialReference.unit_monotone (le_add_right s R))
      (distance_triangle_same _ _ _ _ _ _ (unit_positive r) (to_base U (add_le_add_left s (le_add_right R _)))
        (distance_symmetric _ _ _ _ (unit_positive r) (to_base (stride*V) hV))))

/-- The two raw names agree at independent precisions wherever the
original half-plane guard holds. -/
theorem cross_agreement (q ordinal a b tpos tneg den R stride : PTm n)
    (h : Γ ⊢[PRAAx] RawCharacterCauchyName.source q ordinal a b tpos tneg den R)
    (hs : Γ ⊢[PRAAx] le one stride) :
    Γ ⊢[PRAAx] crossEquivalent RawCharacterGrowingWeightName.nameF RawCharacterStridedName.nameF
      (RawCharacterGrowingWeightName.data q ordinal a b tpos tneg den R)
      (RawCharacterStridedName.data q ordinal a b tpos tneg den R stride) := by
  let f := RawCharacterGrowingWeightName.nameF
  let g := RawCharacterStridedName.nameF
  let x := RawCharacterGrowingWeightName.data q ordinal a b tpos tneg den R
  let y := RawCharacterStridedName.data q ordinal a b tpos tneg den R stride
  have hf := RawCharacterGrowingWeightName.name_pointCN q ordinal a b tpos tneg den R h
  have hd : Γ ⊢[PRAAx] diagonalRate f g x y (two*cofinalWeightCost q R) := by
    ipra_enter with [h' := h] using [RawCharacterCauchyName.subst_source]
    let sh (v : PTm n) := Syn.shift v
    simpa only [diagonalRate,f,g,x,y,sh,Syn.shift,RawCharacterGrowingWeightName.subst_data,
      RawCharacterStridedName.subst_data,RawCharacterWeightPrecision.subst_cofinalWeightCost,
      PTm.subst_mul,two,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using
      same_precision (var 0) (sh q) (sh ordinal) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) (sh R)
        (sh stride) h' (Order.shift_one_le hs)
  dsimp only [RawCharacterCauchyName.source] at h
  ipra_rcases h as ⟨h1, h2, h3, h4, h5, h6⟩
  have hg := RawCharacterStridedName.name_pointCN q ordinal a b tpos tneg den R stride
    (.andI h1 (.andI h2 (.andI h3 (.andI (by ipra_le! with [h4, hs]) (.andI h5 (.andI h6 hs))))))
  exact cross_of_diagonal_rate f g x y (two*cofinalWeightCost q R) hf hg hd

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterStridedAgreement
