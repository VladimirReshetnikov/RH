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
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianRationalHorner (positive_product)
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
  let U := unit p
  let V := unit s
  let W := coefficientCost X
  let Q := quotientCost b D
  let Z := E*(U*U)*V
  have fixed : Γ ⊢[PRAAx] le (num 4*(D*(two*(U*U))*V*T)) Z :=
    le_congr (by dsimp only [E,Z]; ipra_ring) (.eqRefl _) (le_refl Z)
  have coefficients : Γ ⊢[PRAAx] le (num 4*(D*((W*U)*E)*V*T)) Z :=
    le_congr (by ipra_ring) (by dsimp only [Z]; ipra_ring) (mul_le_mul_right (U*E*V) hp)
  have quotientBound : Γ ⊢[PRAAx] le (num 4*(Q*(E*(U*U))*T)) Z :=
    le_congr (by ipra_ring) (by dsimp only [Z]; ipra_ring) (mul_le_mul_right (E*(U*U)) hs)
  have all := add_le_add₂ (add_le_add₂ fixed coefficients) (add_le_add₂ quotientBound (zero_le Z))
  have numeratorEq := natEq (coefficient_numerator (Γ := Γ) X E p)
  apply Common.mul_cancel_le (Common.one_le_succ (num 3))
  apply le_congr _ _ all
  · dsimp only [W,U,V,Q]
    unfold errorDenominator
    apply deriveNat
    ipra_simps
    rw [numeratorEq]
    ring
  · dsimp only [Z,U,V]
    unfold errorDenominator
    ipra_ring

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
  let B := denominatorLinear b
  have hq := h.andE₁
  have ho := h.andE₂.andE₁
  have hb := h.andE₂.andE₂.andE₁
  have ha := h.andE₂.andE₂.andE₂.andE₁
  have hd := h.andE₂.andE₂.andE₂.andE₂
  have h552 : Γ ⊢[PRAAx] le (num 552) (characterClock p) := le_add_right _ _
  have h7 : Γ ⊢[PRAAx] le (num 7) p := le_add_right _ _
  have src : Γ ⊢[PRAAx] RetainedPrimePowerEulerLine.source q o (characterClock p) p den :=
    .andI hq (.andI ho (.andI h552 (.andI h7 hd)))
  have dpos : Γ ⊢[PRAAx] le one D := positive_product _ _ Common.one_le_two
    (positive_product _ _ Common.one_le_two (RetainedFractionalNameInverse.denominator_positive b))
  have epos : Γ ⊢[PRAAx] le one E :=
    positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 7)) dpos) hT
  let N := two*D+num 4*T*Q
  have coverS : Γ ⊢[PRAAx] le N (unit s) := le_trans (binary_length_correct N).andE₁
    (GaussianExponentialReference.unit_monotone (le_add_left (binaryLength N) s₀))
  have twice : Γ ⊢[PRAAx] le (two*D) (unit s) := le_trans (le_add_right _ _) coverS
  have enoughS : Γ ⊢[PRAAx] le (num 4*T*Q) (unit s) := le_trans (le_add_left _ _) coverS
  let g₀ := observationClock s zero b
  let g₁ := observationClock s one b
  let M := num 4*T*D*coefficientCost X
  let C := g₀+g₁+binaryLength M
  have gbase : Γ ⊢[PRAAx] le (g₀+g₁) p := le_trans (le_add_right _ _) (le_add_left C (num 7))
  have g0 : Γ ⊢[PRAAx] le g₀ p := le_trans (le_add_right _ _) gbase
  have g1 : Γ ⊢[PRAAx] le g₁ p := le_trans (le_add_left _ _) gbase
  have enoughP : Γ ⊢[PRAAx] le M (unit p) := le_trans (binary_length_correct M).andE₁
    (GaussianExponentialReference.unit_monotone (le_trans (le_add_left (binaryLength M) (g₀+g₁)) (le_add_left C (num 7))))
  let X₀ := stage (tailIndex s zero b) zero b
  let X₁ := stage (tailIndex s one b) one b
  have later : Γ ⊢[PRAAx] le (X₀+X₁) X := le_add_left _ _
  have x0 : Γ ⊢[PRAAx] le X₀ X := le_trans (le_add_right _ _) later
  have x1 : Γ ⊢[PRAAx] le X₁ X := le_trans (le_add_left _ _) later
  have fit : Γ ⊢[PRAAx] RawCharacterDyadicRate.gap b a b := .andI (le_of_lt ha)
    (le_congr (mul_comm b (succ b)) (.eqRefl _) (mul_le_mul_left b ha))
  have hpK := clock_accepts_floor (Γ := Γ) X p p a b u v den
  have raw := RetainedFractionalNameInverse.cofinal_prefix_lower s X q o (characterClock p) K p a b u v den b h hb fit
    (le_trans (le_congr (one_mul D) (.eqRefl _) (mul_le_mul_right D Common.one_le_two)) twice) src x0
    (add_le_add_left _ (add_le_add_right _ g0)) (le_trans g0 hpK) g0
  have near := RetainedVaryingEulerNamedReadback.euler_near_named_quotient s X q o (characterClock p) p p a b u v den E D
    src hb ha epos (le_add_right _ _) x0 x1 (le_refl _) (le_refl _) g0 g1 dpos twice raw
  have errPos := positive_product _ _ (positive_product _ _ epos (positive_product _ _ (unit_positive p) (unit_positive p)))
    (unit_positive s)
  exact distance_radius_mono _ _ _ _ one T errPos hT (error_paid X p s b D T enoughP enoughS) near

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedEulerQuotientSchedule
