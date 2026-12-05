import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedEulerQuotientSchedule

/-! At every rational point strictly to the right of one, cofinal
finite prime-power Euler sums approximate the genuine product of the first
logarithmic moment name and the reciprocal of the Dirichlet name. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedEulerLogarithmicDerivative

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_symmetric distance_radius_mono)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianNameArithmetic (multiplyF multiplyData multiplyModulus)
open GaussianRootSchedule (binaryLength binary_length_correct)
open RetainedFractionalNameInverse (witness sample_lower reciprocal_input)
open RetainedMobiusRightStripLower (denominatorLinear)
open RawCharacterFractionalLogName (source nameF data characterClock)
open RawCharacterFractionalLogTail (strideBudget)
open RetainedEulerQuotientSchedule (observation cutoff precision observation_later)
open RetainedVaryingEulerCutoffClock (cutoffClock)
open RetainedVaryingEulerProduct (eulerHead)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def quotientF := multiplyF nameF (GaussianNameReciprocal.nameF nameF)

def quotientData (q o a b u v den : PTm n) :=
  multiplyData nameF (GaussianNameReciprocal.nameF nameF) (data q o a b u v den one)
    (GaussianNameReciprocal.nameData (witness b) (data q o a b u v den zero))

theorem quotient_pointCN (q o a b u v den : PTm n) (h : Γ ⊢[PRAAx] source q o a b den) :
    Γ ⊢[PRAAx] GaussianEuclideanDistanceName.pointCN quotientF (quotientData q o a b u v den) := by
  have inv := reciprocal_input q o a b u v den h
  exact GaussianNameArithmetic.multiply_fast _ _ _ _ (RawCharacterFractionalLogName.name_pointCN q o a b u v den one h)
    (GaussianNameReciprocal.name_fast _ _ _ inv.andE₁ inv.andE₂)

/-- The quotient sampling charge uses a bound at the supplied positive gap. -/
def costAtGap (q o a b gapDen u v den : PTm n) :=
  let w := witness b
  let B := two*denominatorLinear b
  let x := data q o a b u v den one
  let z := GaussianNameReciprocal.nameData w (data q o a b u v den zero)
  let e := B*GaussianNameReciprocal.R w*two+(GaussianNameReciprocal.modulus w+one)
  (two*strideBudget one gapDen)*e+(multiplyModulus nameF (GaussianNameReciprocal.nameF nameF) x z+one)

def cost (q o a b u v den : PTm n) := costAtGap q o a b b u v den

private theorem denominator_gap (a b : PTm n) (ha : Γ ⊢[PRAAx] lt b a) :
    Γ ⊢[PRAAx] RawCharacterDyadicRate.gap b a b :=
  .andI (le_of_lt ha) (le_congr (mul_comm b (succ b)) (.eqRefl _) (mul_le_mul_left b ha))

theorem sampled_quotient_at_gap (s q o a b gapDen u v den : PTm n)
    (h : Γ ⊢[PRAAx] source q o a b den)
    (hGapDen : Γ ⊢[PRAAx] le one gapDen)
    (hGap : Γ ⊢[PRAAx] RawCharacterDyadicRate.gap gapDen a b)
    (hs : Γ ⊢[PRAAx] le (two*denominatorLinear b) (unit s)) :
    Γ ⊢[PRAAx] distanceBounded (quotient (ap2 nameF s (data q o a b u v den one))
      (ap2 nameF s (data q o a b u v den zero))) (ap2 quotientF s (quotientData q o a b u v den))
      (costAtGap q o a b gapDen u v den) (unit s) := by
  let w := witness b
  let x := data q o a b u v den one
  let y := data q o a b u v den zero
  let f := GaussianNameReciprocal.nameF nameF
  let z := GaussianNameReciprocal.nameData w y
  let B := two*denominatorLinear b
  have hb := h.andE₂.andE₂.andE₁
  have rawGap := denominator_gap a b h.andE₂.andE₂.andE₂.andE₁
  have low := sample_lower s q o a b u v den b h hb rawGap hs
  have inv := reciprocal_input q o a b u v den h
  have xcn := RawCharacterFractionalLogName.name_pointCN q o a b u v den one h
  have fcn := GaussianNameReciprocal.name_fast nameF w y inv.andE₁ inv.andE₂
  have invDiff := GaussianNameReciprocal.inverse_distance_two _ _ B (GaussianNameReciprocal.R w) two (unit s)
    (positive_product _ _ Common.one_le_two (RetainedFractionalNameInverse.denominator_positive b))
    (GaussianNameReciprocal.R_positive w) (unit_positive s) low
    (GaussianNameReciprocal.tail_lower nameF w y s inv.andE₁ inv.andE₂)
    (GaussianNameReciprocal.tail_sample_distance nameF w y s inv.andE₁)
  have invAt := distance_symmetric _ _ _ _ (unit_positive s)
    (GaussianNameReciprocal.name_sample_error nameF w y s inv.andE₁ inv.andE₂)
  have scalar := distance_triangle_same _ _ _ _ _ _ (unit_positive s) invDiff invAt
  have changed := GaussianRationalRoundedPower.distance_mul_left_one (unit_positive s)
    (RetainedVaryingEulerNamedReadback.logarithmic_name_bound_at_gap s q o a b gapDen u v den h hGapDen hGap) scalar
  have mult := distance_symmetric _ _ _ _ (unit_positive s)
    (GaussianNameRingLaws.multiply_sample_error nameF f x z s xcn fcn)
  exact distance_triangle_same _ _ _ _ _ _ (unit_positive s) changed mult

theorem sampled_quotient (s q o a b u v den : PTm n) (h : Γ ⊢[PRAAx] source q o a b den)
    (hs : Γ ⊢[PRAAx] le (two*denominatorLinear b) (unit s)) :
    Γ ⊢[PRAAx] distanceBounded (quotient (ap2 nameF s (data q o a b u v den one))
      (ap2 nameF s (data q o a b u v den zero))) (ap2 quotientF s (quotientData q o a b u v den))
      (cost q o a b u v den) (unit s) := by
  exact sampled_quotient_at_gap s q o a b b u v den h h.andE₂.andE₂.andE₁
    (denominator_gap a b h.andE₂.andE₂.andE₂.andE₁) hs

def start (q o a b u v den s₀ T : PTm n) :=
  s₀+binaryLength (two*denominatorLinear b+two*T*cost q o a b u v den)

def clock (q o a b u v den s₀ T : PTm n) :=
  observation b (start q o a b u v den s₀ T) (two*T)

theorem clock_later (q o a b u v den s₀ T : PTm n) :
    Γ ⊢[PRAAx] le s₀ (clock q o a b u v den s₀ T) :=
  le_trans (le_add_right _ _) (observation_later _ _ _)

def approximation (q o a b u v den s₀ T : PTm n) :=
  let s := clock q o a b u v den s₀ T
  let X := cutoff b s (two*T)
  let p := precision b s X (two*T)
  let K := cutoffClock X p p a b u v den
  eulerHead q o (characterClock p) p K p a b u v den X

/-- A genuinely named quotient is observed at a cofinal clock. The left
side is a finite prime-power sum with the computed cutoff and input clocks. -/
theorem approximation_at (q o a b u v den s₀ T : PTm n)
    (h : Γ ⊢[PRAAx] source q o a b den) (hT : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] distanceBounded (approximation q o a b u v den s₀ T)
      (ap2 quotientF (clock q o a b u v den s₀ T) (quotientData q o a b u v den)) one T := by
  let s := clock q o a b u v den s₀ T
  let C := cost q o a b u v den
  let B := two*denominatorLinear b
  let N := B+two*T*C
  have h2T := positive_product _ _ Common.one_le_two hT
  have hs : Γ ⊢[PRAAx] le N (unit s) := le_trans (binary_length_correct N).andE₁
    (GaussianExponentialReference.unit_monotone (le_trans (le_add_left (binaryLength N) s₀) (observation_later _ _ _)))
  have common := sampled_quotient s q o a b u v den h (le_trans (le_add_right _ _) hs)
  have pay : Γ ⊢[PRAAx] le (C*(two*T)) (one*unit s) :=
    le_congr (mul_comm (two*T) C) (one_mul _).eqSymm (le_trans (le_add_left (two*T*C) B) hs)
  have right := distance_radius_mono _ _ _ _ one (two*T) (unit_positive s) h2T pay common
  have left := RetainedEulerQuotientSchedule.approximation q o a b u v den (start q o a b u v den s₀ T)
    (two*T) h h2T
  have result := distance_triangle_same _ _ _ _ _ _ h2T left right
  exact distance_radius_mono _ _ _ _ one T h2T hT (le_of_eq_add (d := zero) (by ipra_ring)) result

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedEulerLogarithmicDerivative
