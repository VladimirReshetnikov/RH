import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrimeWindowNearOneHeadClock
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrimeWindowNearOneHeadScale
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterCofinalTail

/-! The actual raw nonprincipal name has logarithmic-size growth
on a small disk about one. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowNearOneRawBound

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexQuarticDyadicTail (subst_dyadic)
open CorrectedCharacterWeightedTail (body)
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same norm_from_distance_same)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrimeWindowNearOneHeadClock (headPrecision precision_pays)
open PrimeWindowNearOneHeadScale (headStage headLogBudget head_guards)
open PrimeWindowNearOneRawHead (head_bound)
open RawCharacterCofinalTail (literal_raw_cofinal)
open RawCharacterPrunedSampling
  (inputPrecision shortCutoff shortPrefix stridedComparisonCost strided_name_against_prefix)
open RawCharacterRealWeightAgreement (rawClock)
open RawCharacterStridedName (data nameF source)
open RawCharacterWeightedPhaseAgreement (displacement)
open RetainedCharacterDyadicCycle (cyclePrecision cycleSamplePrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Inverse radius for the small raw growth disk. The additional one
ensures the bound works even at the smallest input. -/
def growthRadius (q R : PTm n) := succ (headLogBudget q R)

/-- The harmonic head and two unit allowances for the actual raw tail
and name comparison. -/
def growthCap (q R : PTm n) := (one+one)+num 7*(one+growthRadius q R)

private theorem cutoff_mono (q : PTm n) {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le (shortCutoff q a) (shortCutoff q b) :=
  mul_le_mul_left q (GaussianExponentialReference.unit_monotone (mul_le_mul_left two h))

private theorem cutoff_congr (q : PTm n) {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] shortCutoff q a ≐ shortCutoff q b := by
  ipra_congr (shortCutoff (var 0) (var 1) : PTm 2) with [.eqRefl q,h] using [shortCutoff,subst_dyadic]

private theorem prefix_congr (q o c K p a b u v D : PTm n) {N H : PTm n} (h : Γ ⊢[PRAAx] N ≐ H) :
    Γ ⊢[PRAAx] shortPrefix N q o c K p a b u v D ≐ shortPrefix H q o c K p a b u v D :=
  GaussianRationalFiniteSum.sum_index_congr body h (.eqRefl _)

/-- At all precisions paying the raw name's original comparison cost,
the named value is bounded by the logarithmic head budget on the
small physical disk about one. -/
theorem name_bound (s q o a b u v D R stride : PTm n)
    (h : Γ ⊢[PRAAx] source q o a b u v D R stride)
    (hab : Γ ⊢[PRAAx] le b (two*a))
    (hNear : Γ ⊢[PRAAx] bounded (displacement one a b u v D) one (growthRadius q R))
    (hs : Γ ⊢[PRAAx] le (binaryLength (stridedComparisonCost q R stride)) s) :
    Γ ⊢[PRAAx] bounded (ap2 nameF s (data q o a b u v D R stride)) (growthCap q R) one := by
  let t₀ := headStage q R
  let t := s+t₀
  let v₀ := stride*t
  let j := monus v₀ t₀
  let N := shortCutoff q v₀
  let H := shortCutoff q t₀
  let P := inputPrecision s N
  let cl := num 552+num 3*v₀+P
  let c := cycleSamplePrecision q cl
  let p := two*v₀+P+headPrecision H a b u v D
  let K := P+rawClock p b
  let L := growthRadius q R
  let X := ap2 nameF s (data q o a b u v D R stride)
  let V := shortPrefix N q o c K p a b u v D
  let W := shortPrefix H q o c K p a b u v D
  unfold source at h
  ipra_rcases h as ⟨hq, ho, hb, _, hd, hR, hStride⟩
  ipra_rcases head_guards q R hq as ⟨g1, g2, g3⟩
  have hStage : Γ ⊢[PRAAx] le t₀ v₀ := by ipra_le! with [mul_le_mul_right t hStride] using [v₀, t]
  have e := (eq_add_of_le hStage).eqSymm
  have cLate : Γ ⊢[PRAAx] le cl (cyclePrecision q cl) := le_add_left _ _
  have observed := strided_name_against_prefix s t q o c K p a b u v D R stride h
    (le_add_right _ _) (le_trans g1 (cutoff_mono q hStage))
    (add_le_add_right (num 526) (le_trans (le_add_left _ _) cLate))
    (le_add_right _ _) (le_trans (le_add_left _ _) (le_add_right _ _))
  have h1 := le_trans (binary_length_correct (stridedComparisonCost q R stride)).andE₁ (unit_monotone hs)
  have first : Γ ⊢[PRAAx] distanceBounded X V one one :=
    distance_radius_mono _ _ _ _ _ _ (by ipra_pos) (le_refl _) (by ipra_le! with [h1]) observed
  have finite := literal_raw_cofinal t₀ j q o cl K p a b u v D R hq ho hb hab hd hR g1
    (by ipra_le! with [congrMul (.eqRefl two) e] using [p])
    (by ipra_le! with [congrMul (.eqRefl (num 3)) e] using [cl])
  have read : Γ ⊢[PRAAx] shortPrefix (shortCutoff q (t₀+j)) q o c K p a b u v D ≐ V :=
    prefix_congr q o c K p a b u v D (cutoff_congr q e)
  have second : Γ ⊢[PRAAx] distanceBounded V W one one :=
    distance_radius_mono _ _ _ _ _ _ (by ipra_pos) (le_refl _) (by ipra_le! with [g2])
      (distance_congr read (.eqRefl _) (.eqRefl _) (.eqRefl _) finite)
  have Hbound : Γ ⊢[PRAAx] le H (unit L) := le_trans g3 (unit_monotone (le_succ_self _))
  have base := head_bound H q o c K p a b u v D L hq ho
    (le_trans (le_add_right _ _) (le_trans (le_add_right _ _) (le_trans cLate (le_add_right _ _))))
    (by ipra_pos) Hbound hNear hb (le_add_left _ _) (precision_pays H p a b u v D (le_add_left _ _))
  exact norm_from_distance_same (le_refl one)
    (distance_triangle_same _ _ _ _ _ _ (le_refl one) first second) base

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowNearOneRawBound
