import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterFractionalNameAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedFullReportEvaluatorAgreement
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalWeightedApartness

/-! Transfer the actual fractional raw observations and their lower
bounds to the stored Taylor values on the same report vertices. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedFractionalVertexAgreement

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded qsub_canonical)
open GaussianRationalLowerBounds (lower)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_diagonal_at)
open QuadraticRightBoxGrid (centeredVertex)
open RightGridVertexTranslation (centered_vertex_inner_disk)
open RetainedWideVertexAgreement (query_eq_vertex vertex_ordinate_bound)
open RetainedReportVertexAgreement (equivalent_inner_radius)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open RawCharacterFractionalLogName (tailIndex observationClock characterClock)
open RawCharacterFractionalLogTail (stage)
open RawCharacterPrunedSampling (shortPrefix)
open GeneratedExponentTables (count)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem left_guard (a b : PTm n) (h : Γ ⊢[PRAAx] lt b a) :
    Γ ⊢[PRAAx] le b (num 32*a) :=
  le_trans (le_of_lt h) (le_congr (one_mul a) (.eqRefl _)
    (mul_le_mul_right a (Common.one_le_succ (num 31))))

/-- The stored Taylor chart and the actual fractional Dirichlet sum
name the same point at a right-of-one vertex of the original grid. -/
theorem cross_agreement (q o J a b H j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a)
    (hr : Γ ⊢[PRAAx] le a (num 4*b)) (hj : Γ ⊢[PRAAx] le j (two*(b*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    Γ ⊢[PRAAx] crossEquivalent RetainedTaylorEvaluationName.nameF RawCharacterFractionalLogName.nameF
      (RetainedTaylorEvaluationName.data q o J (centeredVertex J b H a j))
      (RawCharacterFractionalLogName.data q o a b j (b*H) b zero) := by
  let z := centeredVertex J b H a j
  let R := RetainedFullReportEvaluatorAgreement.rawData q o a b j (b*H) b H
  let y := RawCharacterFractionalLogName.data q o a b j (b*H) b zero
  have left := left_guard a b ha
  have hRaw : Γ ⊢[PRAAx] RawCharacterStridedName.source q o a b j (b*H) b H (num 16) :=
    .andI hq (.andI ho (.andI hb (.andI (le_congr (.eqRefl _) (by ipra_ring) left) (.andI hb
      (.andI (vertex_ordinate_bound b H j hb hj) (Common.one_le_succ (num 15)))))))
  exact cross_trans RetainedTaylorEvaluationName.nameF RawCharacterStridedName.nameF
    RawCharacterFractionalLogName.nameF (RetainedTaylorEvaluationName.data q o J z) R y
    (RetainedFullReportEvaluatorAgreement.cross_agreement_at_vertex q o J b H a j hq ho hb left hr hj hH)
    (RawCharacterFractionalNameAgreement.cross_agreement q o a b j (b*H) b H (num 16) hRaw ha)

private theorem taylor_source (q o J a b H j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a)
    (hr : Γ ⊢[PRAAx] le a (num 4*b)) (hj : Γ ⊢[PRAAx] le j (two*(b*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    Γ ⊢[PRAAx] RetainedTaylorEvaluationName.source q o J (centeredVertex J b H a j) := by
  have ord := le_congr (.eqRefl _) (congrMul (.eqRefl _) (mul_comm b H)) hj
  have disk := centered_vertex_inner_disk J b H a j hb (left_guard a b ha) hr ord hH
  have read := query_eq_vertex J b H a j hb
  exact .andI (Common.pos_of_one_le hq) (.andI ho (.andI
    (GaussianRationalHorner.canonical_congr read.eqSymm (qsub_canonical _ _)) (equivalent_inner_radius J _ disk)))

/-- A paid lower bound on a late literal raw prefix gives half that
bound at the actual stored Taylor vertex. -/
theorem stored_lower_from_prefix (s M q o J k a b H j c K p D : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a)
    (hr : Γ ⊢[PRAAx] le a (num 4*b)) (hj : Γ ⊢[PRAAx] le j (two*(b*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hRaw : Γ ⊢[PRAAx] RetainedPrimePowerEulerLine.source q o c p b)
    (hM : Γ ⊢[PRAAx] le (stage (tailIndex s zero b) zero b) M)
    (hC : Γ ⊢[PRAAx] le (characterClock (observationClock s zero b)) c)
    (hK : Γ ⊢[PRAAx] le (observationClock s zero b) K)
    (hP : Γ ⊢[PRAAx] le (observationClock s zero b) p)
    (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock s) k)
    (hD : Γ ⊢[PRAAx] le one D) (hs : Γ ⊢[PRAAx] le (num 8*D) (unit s))
    (hLower : Γ ⊢[PRAAx] lower (shortPrefix M q o c K p a b j (b*H) b) one D) :
    Γ ⊢[PRAAx] lower (RetainedTaylorEvaluationName.scheduled q o J k (centeredVertex J b H a j))
      one (two*D) := by
  let z := centeredVertex J b H a j
  let P := shortPrefix M q o c K p a b j (b*H) b
  let T := RetainedTaylorEvaluationName.scheduled q o J k z
  let U := ap2 RetainedTaylorEvaluationName.nameF s (RetainedTaylorEvaluationName.data q o J z)
  let V := ap2 RawCharacterFractionalLogName.nameF s (RawCharacterFractionalLogName.data q o a b j (b*H) b zero)
  have hU := unit_positive (Γ := Γ) s
  have hF : Γ ⊢[PRAAx] RawCharacterFractionalLogName.source q o a b b :=
    .andI hq (.andI ho (.andI hb (.andI ha hb)))
  have rawNear : Γ ⊢[PRAAx] distanceBounded P V one (unit s) :=
    distance_congr (.eqRefl _) (RawCharacterFractionalLogName.sample_at s q o a b j (b*H) b zero).eqSymm
      (.eqRefl _) (.eqRefl _)
      (RawCharacterFractionalNameAgreement.prefix_against_name s M q o c K p a b j (b*H) b hF hRaw hM hC hK hP)
  have eq : Γ ⊢[PRAAx] distanceBounded U V two (unit s) :=
    cross_diagonal_at s (cross_agreement q o J a b H j hq ho hb ha hr hj hH)
  have scheduledNear : Γ ⊢[PRAAx] distanceBounded T U one (unit s) :=
    distance_congr (.eqRefl _) (RetainedTaylorEvaluationName.sample_at s q o J z).eqSymm (.eqRefl _) (.eqRefl _)
      (RetainedTaylorEvaluationName.later_observation s k q o J z (taylor_source q o J a b H j hq ho hb ha hr hj hH) hk)
  have rawTo := distance_triangle_same P V U one two (unit s) hU rawNear
    (distance_symmetric U V two (unit s) hU eq)
  have full : Γ ⊢[PRAAx] distanceBounded P T (num 4) (unit s) :=
    distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
      (distance_triangle_same P U T (one+two) one (unit s) hU rawTo
        (distance_symmetric T U one (unit s) hU scheduledNear))
  have h2D := positive_product two D Common.one_le_two hD
  have paid := distance_radius_mono P T (num 4) (unit s) one (two*D) hU h2D
    (le_congr (by ipra_ring) (one_mul _).eqSymm hs) full
  exact GaussianRationalWeightedApartness.lower_after_relative_error P T one D one hD (le_refl _) hLower
    (distance_congr (.eqRefl _) (.eqRefl _) (one_mul _).eqSymm (.eqRefl _) paid)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedFractionalVertexAgreement
