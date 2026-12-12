import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedVaryingEulerNamedReadback
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.RetainedFractionalNameInverse

/-! A single computable schedule for comparing the actual truncated
Euler series with the ratio of independently sampled logarithmic and
ordinary Dirichlet names, to any requested rational tolerance. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedEulerQuotientSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalQuotientPerturbation (quotient)
open RawCharacterFractionalLogName (source observationClock tailIndex characterClock nameF data)
open RawCharacterFractionalLogTail (stage strideBudget)
open RetainedVaryingEulerProduct (threshold eulerHead errorNumerator errorDenominator)
open RetainedVaryingEulerCutoffClock (cutoffClock clock_accepts_floor)
open RetainedVaryingEulerCoefficient (logError)
open RetainedVaryingEulerCutoff (rowBudget)
open ChangedLevelPrimeFactor (sampleCost)
open RetainedMobiusRightStripLower (denominatorLinear)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def lowerDen (b : PTm n) := two*(two*denominatorLinear b)

def coefficientCost (X : PTm n) := X*(succ X*(binaryLength X*sampleCost)+logError X)

def quotientCost (b D : PTm n) := one*D+(two*strideBudget one b)*(D*(two*D)*one)

def accuracy (b T : PTm n) := num 8*lowerDen b*T

def observation (b s₀ T : PTm n) := s₀+binaryLength (two*lowerDen b+num 4*T*quotientCost b (lowerDen b))

def cutoff (b s T : PTm n) :=
  threshold b (accuracy b T)+(stage (tailIndex s zero b) zero b+stage (tailIndex s one b) one b)

def precision (b s X T : PTm n) :=
  num 7+((observationClock s zero b+observationClock s one b)+binaryLength (num 4*T*lowerDen b*coefficientCost X))

theorem observation_later (b s₀ T : PTm n) : Γ ⊢[PRAAx] le s₀ (observation b s₀ T) := le_add_right _ _

private theorem coefficient_numerator (X E p : PTm n) :
    Γ ⊢[PRAAx] errorNumerator X p p E ≐ two*(unit p*unit p)+(coefficientCost X*unit p)*E := by
  unfold errorNumerator rowBudget coefficientCost
  ipra_ring

private theorem error_paid (X p s b D T : PTm n) (hp : Γ ⊢[PRAAx] le (num 4*T*D*coefficientCost X) (unit p))
    (hs : Γ ⊢[PRAAx] le (num 4*T*quotientCost b D) (unit s)) :
    let E := num 8*D*T
    Γ ⊢[PRAAx] le
      (((D*errorNumerator X p p E)*unit s+quotientCost b D*errorDenominator p p E)*T)
      (one*(errorDenominator p p E*unit s)) := by
  intro E
  have h1 := mul_le_mul_right (unit p*E*unit s) hp
  have h2 := mul_le_mul_right (E*(unit p*unit p)) hs
  ipra_rw [coefficient_numerator X E p]
  apply Common.mul_cancel_le (by ipra_pos : Γ ⊢[PRAAx] le one (num 4))
  ipra_le! with [h1, h2] using [E, errorDenominator]

/-- No analytic lower-bound, cutoff, precision, or character-clock
assumption remains beyond the right-half-plane source and positive T. -/
theorem approximation (q o a b u v den s₀ T : PTm n)
    (h : Γ ⊢[PRAAx] source q o a b den) (hT : Γ ⊢[PRAAx] le one T) :
    let s := observation b s₀ T
    let X := cutoff b s T
    let p := precision b s X T
    let K := cutoffClock X p p a b u v den
    let U := ap2 nameF s (data q o a b u v den one)
    let V := ap2 nameF s (data q o a b u v den zero)
    Γ ⊢[PRAAx] distanceBounded (eulerHead q o (characterClock p) p K p a b u v den X) (quotient U V) one T := by
  intro s X p K U V
  let D := lowerDen b
  let E := accuracy b T
  let Q := quotientCost b D
  unfold source at h
  ipra_rcases h as ⟨hq, ho, hb, ha, hd⟩
  have src : Γ ⊢[PRAAx] RetainedPrimePowerEulerLine.source q o (characterClock p) p den :=
    .andI hq (.andI ho (.andI (le_add_right _ _) (.andI (le_add_right _ _) hd)))
  have dpos : Γ ⊢[PRAAx] le one D := by
    have _ := RetainedFractionalNameInverse.denominator_positive (Γ := Γ) b
    ipra_pos using [D, lowerDen]
  have epos : Γ ⊢[PRAAx] le one E := by ipra_pos
  let N := two*D+num 4*T*Q
  have coverS : Γ ⊢[PRAAx] le N (unit s) :=
    le_trans (binary_length_correct N).andE₁ (GaussianExponentialReference.unit_monotone (le_add_left (binaryLength N) s₀))
  have twice : Γ ⊢[PRAAx] le (two*D) (unit s) := le_trans (le_add_right _ _) coverS
  let g₀ := observationClock s zero b
  let g₁ := observationClock s one b
  let M := num 4*T*D*coefficientCost X
  have g0 : Γ ⊢[PRAAx] le g₀ p := by ipra_le! using [g₀, p, precision]
  have g1 : Γ ⊢[PRAAx] le g₁ p := by ipra_le! using [g₁, p, precision]
  have enoughP : Γ ⊢[PRAAx] le M (unit p) :=
    le_trans (binary_length_correct M).andE₁
      (GaussianExponentialReference.unit_monotone (by ipra_le! using [p, precision, M, D]))
  let X₀ := stage (tailIndex s zero b) zero b
  let X₁ := stage (tailIndex s one b) one b
  have x0 : Γ ⊢[PRAAx] le X₀ X := by ipra_le! using [X₀, X, cutoff]
  have x1 : Γ ⊢[PRAAx] le X₁ X := by ipra_le! using [X₁, X, cutoff]
  have fit : Γ ⊢[PRAAx] RawCharacterDyadicRate.gap b a b :=
    .andI (le_of_lt ha) (by ipra_le! with [mul_le_mul_left b ha])
  have hpK := clock_accepts_floor (Γ := Γ) X p p a b u v den
  have raw := RetainedFractionalNameInverse.cofinal_prefix_lower s X q o (characterClock p) K p a b u v den b h hb fit
    (by ipra_le! with [twice] using [D, lowerDen]) src x0 (add_le_add_left _ (add_le_add_right _ g0))
    (le_trans g0 hpK) g0
  have near := RetainedVaryingEulerNamedReadback.euler_near_named_quotient s X q o (characterClock p) p p a b u v den E D
    src hb ha epos (le_add_right _ _) x0 x1 (le_refl _) (le_refl _) g0 g1 dpos twice raw
  refine distance_radius_mono _ _ _ _ one T ?_ hT
    (error_paid X p s b D T enoughP (le_trans (le_add_left _ _) coverS)) near
  ipra_pos

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedEulerQuotientSchedule
