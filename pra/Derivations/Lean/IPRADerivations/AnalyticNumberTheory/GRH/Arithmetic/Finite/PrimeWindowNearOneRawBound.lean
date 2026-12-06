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
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open ComplexQuarticDyadicTail (subst_dyadic)
open CorrectedCharacterWeightedTail (body)
open GaussianCoefficientNameBounds (unit unit_positive)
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
  have hq := h.andE₁
  have ho := h.andE₂.andE₁
  have hb := h.andE₂.andE₂.andE₁
  have hd := h.andE₂.andE₂.andE₂.andE₂.andE₁
  have hR := h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hStride := h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  have guards := head_guards q R hq
  have hStage : Γ ⊢[PRAAx] le t₀ v₀ := le_trans (le_add_left _ _)
    (le_congr (one_mul t) (.eqRefl _) (mul_le_mul_right t hStride))
  have e := (eq_add_of_le hStage).eqSymm
  have cLate : Γ ⊢[PRAAx] le cl (cyclePrecision q cl) := le_add_left _ _
  have cReady : Γ ⊢[PRAAx] le (num 552) c :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) (le_trans cLate (le_add_right _ _)))
  have cPaid : Γ ⊢[PRAAx] le (phasePrecisionFloor P) c :=
    add_le_add_right (num 526) (le_trans (le_add_left _ _) cLate)
  have start : Γ ⊢[PRAAx] le R N := le_trans guards.andE₁ (cutoff_mono q hStage)
  have observed := strided_name_against_prefix s t q o c K p a b u v D R stride h
    (le_add_right _ _) start cPaid (le_add_right _ _) (le_trans (le_add_left _ _) (le_add_right _ _))
  have first : Γ ⊢[PRAAx] distanceBounded X V one one :=
    distance_radius_mono _ _ _ _ _ _ (unit_positive s) (le_refl _)
      (le_congr (Common.mul_one_right _).eqSymm (one_mul _).eqSymm
        (le_trans (binary_length_correct (stridedComparisonCost q R stride)).andE₁ (unit_monotone hs))) observed
  have pTail : Γ ⊢[PRAAx] le (two*(t₀+j)) p :=
    le_congr (congrMul (.eqRefl _) e).eqSymm (.eqRefl _) (le_trans (le_add_right _ _) (le_add_right _ _))
  have cTail : Γ ⊢[PRAAx] le (num 3*(t₀+j)) cl :=
    le_congr (congrMul (.eqRefl _) e).eqSymm (.eqRefl _) (le_trans (le_add_left _ _) (le_add_right _ _))
  have finite := literal_raw_cofinal t₀ j q o cl K p a b u v D R hq ho hb hab hd hR guards.andE₁ pTail cTail
  have read : Γ ⊢[PRAAx] shortPrefix (shortCutoff q (t₀+j)) q o c K p a b u v D ≐ V :=
    prefix_congr q o c K p a b u v D (cutoff_congr q e)
  have second : Γ ⊢[PRAAx] distanceBounded V W one one :=
    distance_radius_mono _ _ _ _ _ _ (unit_positive t₀) (le_refl _)
      (le_congr (Common.mul_one_right _).eqSymm (one_mul _).eqSymm guards.andE₂.andE₁)
      (distance_congr read (.eqRefl _) (.eqRefl _) (.eqRefl _) finite)
  have Hbound : Γ ⊢[PRAAx] le H (unit L) := le_trans guards.andE₂.andE₂ (unit_monotone (le_succ_self _))
  have base := head_bound H q o c K p a b u v D L hq ho cReady (Common.one_le_succ _) Hbound
    hNear hb (le_add_left _ _) (precision_pays H p a b u v D (le_add_left _ _))
  exact norm_from_distance_same (le_refl one)
    (distance_triangle_same _ _ _ _ _ _ (le_refl one) first second) base

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowNearOneRawBound
