import IPRADerivations.Analysis.Euler.Integration.Parts.Recurrences.GaussianEulerIntegrationByPartsParameterShift
import IPRADerivations.Analysis.Gamma.EulerProducts.Exponents.Folded.GaussianGammaFoldedApproximantBalance
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPositiveLaplaceExponentialRepresentative
import IPRADerivations.Analysis.Stirling.Duplication.GaussianStirlingDuplicationLogs

/-!
# Products of power names, and the barrier's exponential as a power name

Write `L(a/b)` for the named positive rational logarithm (`GaussianPositiveRationalLogarithm`)
and, for a Gaussian rational constant `c`, `P_c(a/b) = exp(c·L(a/b))` for the exponential name of
the named product `c·L(a/b)` at its own disk (`powerData c a b`). The Euler power name of
`GaussianEulerIntegrandName` is the case `c = z/B − 1`: `powerData z B a b` is literally
`powerData (coefficient z B) a b` (`power_data_eq`), so `point p z B a b` is the sample of
`P_{z/B−1}(a/b)` at the clock `p`.

The barrier of the window is compared (`PrimeRemainderPositiveLaplaceBarrierAgreement`) with twice
the exponential representative of `exp((j/w)·L(b/a))`
(`PrimeRemainderPositiveLaplaceRationalExponential`, `…ExponentialRepresentative`).

## Results (named equivalences, arbitrary terms, `1 ≤ a`, `1 ≤ b`)

* `swap_exponent`: `c·L(b/a) ≡ (−c)·L(a/b)` (from `L(b/a) ≡ −L(a/b)`,
  `GaussianStirlingDuplicationLogs.rational_inverse`, by an explicit diagonal envelope);
* `exponent_add`: `c₁·L + c₂·L ≡ c₃·L` when `c₃ = c₁ + c₂` (right distributivity);
* `power_product`: `P_{c₁}·P_{c₂} ≡ P_{c₃}` when `c₃ = c₁ + c₂` (exponential addition);
* `rational_power`: `exp((j/w)·L(b/a)) ≡ P_{−j/w}(a/b)`;
* `representative_power`: the exponential representative of the barrier is `≡ P_{−j/w}(a/b)`
  (`1 ≤ w`);
* `mellin_barrier_product`: the Mellin power `point(·, z/B + 1, a, b)`'s name times the barrier's
  representative is `≡` the Euler power name at `(z', B')` whenever
  `z'/B' − 1 = z/B − j/w` (`hcoef`, an identity of canonical Gaussian rationals).

Not proved here: nothing beyond the displayed hypotheses (`source a b`, `1 ≤ w`, `hcoef`). The
sample-level consequences are in `ClosedFormsBarrierNode`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ClosedFormsPowerNames

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianEuclideanDistanceName (pointCN)
open GaussianEulerIntegrandName (coefficient logarithmF powerExponentF powerF)
open GaussianGammaCanonicalExponent (constantF constant_regular constant_at)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNameArithmetic (addF addData add_fast multiplyF multiplyData multiply_fast multiplyModulus)
open GaussianNameEquivalence (crossEquivalent cross_refl cross_symm cross_trans)
open GaussianPositiveRationalLogarithm (logF source)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalHorner (qadd qmul qzero)
open GaussianRationalMetric (qnegative qsub distanceBounded bounded)
open GaussianRationalSyntheticDivision (qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

abbrev RatExp := PrimeRemainderPositiveLaplaceRationalExponential.nameF
abbrev RepF := PrimeRemainderPositiveLaplaceExponentialRepresentative.nameF

/-! ### `c·L(b/a) ≡ (−c)·L(a/b)` -/

def swapLeft (c a b : PTm n) : PTm n := multiplyData constantF logF c (GaussianPositiveRationalLogarithm.data b a)
def swapRight (c a b : PTm n) : PTm n :=
  multiplyData constantF logF (qnegative c) (GaussianPositiveRationalLogarithm.data a b)
def swapBudget (c a b : PTm n) : PTm n :=
  (multiplyModulus constantF logF c (GaussianPositiveRationalLogarithm.data b a)+one+
    GaussianNameBounds.U constantF c*(two+(two+one)))+
  (multiplyModulus constantF logF (qnegative c) (GaussianPositiveRationalLogarithm.data a b)+one)

ipra_subst swapLeft
ipra_subst swapRight
ipra_subst swapBudget

theorem negative_move (x y : PTm n) : Γ ⊢[PRAAx] qmul (qnegative x) y ≐ qmul x (qnegative y) :=
  (GaussianInverseBinomialRows.negative_product x y).eqSymm.eqTrans
    ((GaussianInverseBinomialRows.negative_congr (GaussianRationalPowerAlgebra.qmul_commutative x y)).eqTrans
      ((GaussianInverseBinomialRows.negative_product y x).eqTrans (GaussianRationalPowerAlgebra.qmul_commutative _ _)))

theorem zero_sub (a : PTm n) : Γ ⊢[PRAAx] qsub qzero a ≐ qnegative a :=
  (GaussianReciprocalHorner.qadd_commutative qzero (qnegative a)).eqTrans
    (GaussianReciprocalHorner.qadd_zero_right _ (GaussianRationalMetric.qnegative_canonical a))

theorem constant_bound (c : PTm n) : Γ ⊢[PRAAx] bounded c (GaussianNameBounds.U constantF c) one :=
  GaussianRationalReciprocal.bound_congr (constant_at zero c) (.eqRefl _) (.eqRefl _)
    (GaussianNameBounds.sample_bound constantF c zero (constant_regular c))

theorem swap_at (c a b k : PTm n) (h : Γ ⊢[PRAAx] source a b) :
    Γ ⊢[PRAAx] distanceBounded (ap2 powerExponentF k (swapLeft c a b)) (ap2 powerExponentF k (swapRight c a b))
      (swapBudget c a b) (unit k) := by
  let L₀ := GaussianPositiveRationalLogarithm.data a b
  let M₀ := GaussianPositiveRationalLogarithm.data b a
  let L := ap2 logF k L₀
  let M := ap2 logF k M₀
  have hr : Γ ⊢[PRAAx] source b a := .andI h.andE₂ h.andE₁
  have hL := GaussianPositiveRationalLogarithm.name_regular a b h
  have hM := GaussianPositiveRationalLogarithm.name_regular b a hr
  have hk := unit_positive (Γ := Γ) k
  have d1 : Γ ⊢[PRAAx] distanceBounded (ap2 powerExponentF k (swapLeft c a b)) (qmul c M)
      (multiplyModulus constantF logF c M₀+one) (unit k) :=
    distance_congr (.eqRefl _) (qmul_congr (constant_at k c) (.eqRefl _)) (.eqRefl _) (.eqRefl _)
      (GaussianNameRingLaws.multiply_sample_error constantF logF c M₀ k (constant_regular c) hM)
  have inv := GaussianStirlingDuplicationLogs.rational_inverse b a hr
  have d2a := GaussianNameEquivalence.cross_diagonal_at k inv
  have d2b := GaussianNameRingLaws.negative_sample_error logF L₀ k hL
  have d2 : Γ ⊢[PRAAx] distanceBounded M (qnegative L) (two+(two+one)) (unit k) :=
    distance_congr (.eqRefl _) (zero_sub L) (.eqRefl _) (.eqRefl _) (distance_triangle_same _ _ _ _ _ _ hk d2a d2b)
  have d3 := GaussianRationalRoundedPower.distance_mul_left_one hk (constant_bound c) d2
  have d3' : Γ ⊢[PRAAx] distanceBounded (qmul c M) (qmul (qnegative c) L)
      (GaussianNameBounds.U constantF c*(two+(two+one))) (unit k) :=
    distance_congr (.eqRefl _) (negative_move c L).eqSymm (.eqRefl _) (.eqRefl _) d3
  have d4raw := GaussianNameRingLaws.multiply_sample_error constantF logF (qnegative c) L₀ k (constant_regular _) hL
  have d4 : Γ ⊢[PRAAx] distanceBounded (qmul (qnegative c) L) (ap2 powerExponentF k (swapRight c a b))
      (multiplyModulus constantF logF (qnegative c) L₀+one) (unit k) :=
    distance_symmetric _ _ _ _ hk
      (distance_congr (.eqRefl _) (qmul_congr (constant_at k _) (.eqRefl _)) (.eqRefl _) (.eqRefl _) d4raw)
  exact distance_triangle_same _ _ _ _ _ _ hk (distance_triangle_same _ _ _ _ _ _ hk d1 d3') d4

theorem swap_left_regular (c a b : PTm n) (h : Γ ⊢[PRAAx] source a b) :
    Γ ⊢[PRAAx] pointCN powerExponentF (swapLeft c a b) :=
  multiply_fast _ _ _ _ (constant_regular c) (GaussianPositiveRationalLogarithm.name_regular b a (.andI h.andE₂ h.andE₁))

theorem swap_right_regular (c a b : PTm n) (h : Γ ⊢[PRAAx] source a b) :
    Γ ⊢[PRAAx] pointCN powerExponentF (swapRight c a b) :=
  multiply_fast _ _ _ _ (constant_regular _) (GaussianPositiveRationalLogarithm.name_regular a b h)

/-- **`c·L(b/a) ≡ (−c)·L(a/b)`.** -/
theorem swap_exponent (c a b : PTm n) (h : Γ ⊢[PRAAx] source a b) :
    Γ ⊢[PRAAx] crossEquivalent powerExponentF powerExponentF (swapLeft c a b) (swapRight c a b) := by
  apply GaussianNameRingLaws.equivalent_of_envelope _ _ _ _ (swapBudget c a b)
    (swap_left_regular c a b h) (swap_right_regular c a b h)
  ipra_enter with [hs := h] using [GaussianPositiveRationalLogarithm.subst_source, subst_swapLeft,
    subst_swapRight, subst_swapBudget]
  exact swap_at _ _ _ (var 0) hs

/-! ### Power names at a constant coefficient -/

def expData (c a b : PTm n) : PTm n :=
  multiplyData constantF logarithmF c (GaussianPositiveRationalLogarithm.data a b)
def powerRadius (c a b : PTm n) : PTm n := GaussianNameBounds.U powerExponentF (expData c a b)
def powerData (c a b : PTm n) : PTm n := GaussianRadiusExponentialName.data (powerRadius c a b) (expData c a b)

theorem power_data_eq (z B a b : PTm n) :
    GaussianEulerIntegrandName.powerData z B a b = powerData (coefficient z B) a b := rfl

theorem exponent_regular (c a b : PTm n) (h : Γ ⊢[PRAAx] source a b) :
    Γ ⊢[PRAAx] pointCN powerExponentF (expData c a b) :=
  multiply_fast _ _ _ _ (constant_regular _) (GaussianPositiveRationalLogarithm.name_regular a b h)

theorem exponent_input (c a b : PTm n) (h : Γ ⊢[PRAAx] source a b) :
    Γ ⊢[PRAAx] GaussianRadiusExponentialName.input powerExponentF (powerRadius c a b) (expData c a b) :=
  GaussianGammaFiniteApproximantName.exponential_input _ _ (exponent_regular c a b h)

theorem power_regular (c a b : PTm n) (h : Γ ⊢[PRAAx] source a b) :
    Γ ⊢[PRAAx] pointCN powerF (powerData c a b) :=
  GaussianRadiusExponentialName.name_regular _ _ _ (exponent_input c a b h)

/-- **Right distributivity**: `c₁·L + c₂·L ≡ c₃·L` when `c₃ = c₁ + c₂`. -/
theorem exponent_add (c₁ c₂ c₃ a b : PTm n) (h : Γ ⊢[PRAAx] source a b)
    (he : Γ ⊢[PRAAx] c₃ ≐ qadd c₁ c₂) :
    Γ ⊢[PRAAx] crossEquivalent (addF powerExponentF powerExponentF) powerExponentF
      (addData (expData c₁ a b) (expData c₂ a b)) (expData c₃ a b) := by
  let y := GaussianPositiveRationalLogarithm.data a b
  have h1 := constant_regular (Γ := Γ) c₁
  have h2 := constant_regular (Γ := Γ) c₂
  have h3 := constant_regular (Γ := Γ) c₃
  have hl := GaussianPositiveRationalLogarithm.name_regular a b h
  have distribute := GaussianNameRingLaws.right_distributive constantF constantF logarithmF c₁ c₂ y h1 h2 hl
  have coeff := cross_trans _ _ _ _ _ _ (GaussianGammaEulerShift.constant_sum_cross c₁ c₂)
    (GaussianGammaWeierstrassApproximant.constant_data_cross _ _ he.eqSymm)
  have last := GaussianGammaAdjacentCutoff.multiply_cross (addF constantF constantF) constantF logarithmF logarithmF
    (addData c₁ c₂) c₃ y y (add_fast _ _ _ _ h1 h2) h3 hl hl coeff (cross_refl _ _ hl)
  exact cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ distribute) last

/-- **Powers multiply**: `P_{c₁}·P_{c₂} ≡ P_{c₃}` when `c₃ = c₁ + c₂`. -/
theorem power_product (c₁ c₂ c₃ a b : PTm n) (h : Γ ⊢[PRAAx] source a b)
    (he : Γ ⊢[PRAAx] c₃ ≐ qadd c₁ c₂) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF powerF powerF) powerF
      (multiplyData powerF powerF (powerData c₁ a b) (powerData c₂ a b)) (powerData c₃ a b) :=
  GaussianGammaFoldedApproximantBalance.exponential_product_equivalent powerExponentF powerExponentF powerExponentF
    _ _ _ _ _ _ (exponent_input c₁ a b h) (exponent_input c₂ a b h) (exponent_input c₃ a b h)
    (exponent_add c₁ c₂ c₃ a b h he)

/-! ### The barrier's exponential -/

/-- `exp((j/w)·L(b/a)) ≡ P_{−j/w}(a/b)`. -/
theorem rational_power (a b j w : PTm n) (h : Γ ⊢[PRAAx] source a b) :
    Γ ⊢[PRAAx] crossEquivalent RatExp powerF (PrimeRemainderPositiveLaplaceRationalExponential.data a b j w)
      (powerData (qnegative (radiusPoint j w)) a b) :=
  GaussianExponentialRadiusIndependence.independent_radii_proper
    PrimeRemainderPositiveLaplaceRationalExponential.exponentF powerExponentF _ _ _ _
    (GaussianGammaFiniteApproximantName.exponential_input _ _
      (PrimeRemainderPositiveLaplaceRationalExponential.exponent_regular a b j w h.andE₁ h.andE₂))
    (exponent_input _ a b h) (swap_exponent (radiusPoint j w) a b h)

/-- The barrier's exponential representative is the power name at `−j/w`. -/
theorem representative_power (a b j w : PTm n) (h : Γ ⊢[PRAAx] source a b) (hw : Γ ⊢[PRAAx] le one w) :
    Γ ⊢[PRAAx] crossEquivalent RepF powerF (PrimeRemainderPositiveLaplaceExponentialRepresentative.data a b j w)
      (powerData (qnegative (radiusPoint j w)) a b) :=
  cross_trans _ _ _ _ _ _
    (PrimeRemainderPositiveLaplaceExponentialRepresentative.original_exponential a b j w h.andE₁ h.andE₂ hw)
    (rational_power a b j w h)

theorem representative_regular (a b j w : PTm n) (h : Γ ⊢[PRAAx] source a b) :
    Γ ⊢[PRAAx] pointCN RepF (PrimeRemainderPositiveLaplaceExponentialRepresentative.data a b j w) :=
  PrimeRemainderPositiveLaplaceExponentialRepresentative.name_regular a b j w h.andE₁ h.andE₂

/-- **The Mellin power times the barrier's representative** is the Euler power name at `(z', B')`
when `z'/B' − 1 = z/B − j/w`. -/
theorem mellin_barrier_product (z B z' B' a b j w : PTm n) (h : Γ ⊢[PRAAx] source a b)
    (hw : Γ ⊢[PRAAx] le one w)
    (hcoef : Γ ⊢[PRAAx] coefficient z' B' ≐ qadd (coefficient (shifted z B) B) (qnegative (radiusPoint j w))) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF powerF RepF) powerF
      (multiplyData powerF RepF (GaussianEulerIntegrandName.powerData (shifted z B) B a b)
        (PrimeRemainderPositiveLaplaceExponentialRepresentative.data a b j w))
      (GaussianEulerIntegrandName.powerData z' B' a b) := by
  let c₁ := coefficient (shifted z B) B
  let c₂ := qnegative (radiusPoint j w)
  have hμ := power_regular c₁ a b h
  have swap := GaussianGammaAdjacentCutoff.multiply_cross powerF powerF RepF powerF
    (powerData c₁ a b) (powerData c₁ a b) _ (powerData c₂ a b) hμ hμ
    (representative_regular a b j w h) (power_regular c₂ a b h) (cross_refl _ _ hμ) (representative_power a b j w h hw)
  exact cross_trans _ _ _ _ _ _ swap (power_product c₁ c₂ (coefficient z' B') a b h hcoef)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ClosedFormsPowerNames
