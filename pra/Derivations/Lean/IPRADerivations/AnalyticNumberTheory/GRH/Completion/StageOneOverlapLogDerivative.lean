import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRetainedRealLogDerivative
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedEulerFixedGapQuotientBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.StageOneOverlapDerivative
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics
import IPRADerivations.Foundations.PowerTactics
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-!
# The Taylor logarithmic derivative against the progression quotient at complex points

`PrimeRemainderRetainedRealLogDerivative.logarithmic_derivative_against_progression` compares the
sign-adjusted logarithmic derivative `−P'/P` of the retained Taylor polynomial `P` with the
strict-right progression quotient `(Σ χ(m) log m · m^{-s}) / (Σ χ(m) m^{-s})` (the Gaussian name
`quotientF` of `−L'/L(s,χ) = Σ Λ(m)χ(m) m^{-s}`) at real points `s = a/b ∈ (1,3]`. This module
proves the same at the complex points

  `s = a/b + i·(j − b·H)/b`,   `b < a ≤ 3b`,   `j ≤ 2·b·H`,   `H ≤ J + 8`,

i.e. at every rational point of the rectangle `1 < Re s ≤ 3`, `|Im s| ≤ H` of the chart of level
`J`, with the real part represented with denominator `b`:

* `logarithmic_derivative_against_progression`: for every requested precision `r`, every Taylor
  stage `k ≥ taylorStage r q J b` and every name precision `t ≥ progressionPrecision r b`,
  `| −P'/P(s) − quotientF_t(s) | ≤ 1/2^r`. The stage and the precision depend only on `r`, the
  modulus data `q, J` and the denominator `b` of the real part, NOT on the ordinate or the
  character index `o`: the quotient sampling charge is replaced by its fixed-gap cap
  `RetainedEulerFixedGapQuotientBudget.costCap b b` (the real version uses the point's own charge).
* `logarithmic_derivative_against_euler_head`: the same Taylor quantity is within `2/2^r` of a
  literal finite prime-power sum `Σ_{p^ν ≤ X} χ(p^ν) log p · p^{-νs}`
  (`RetainedEulerLogarithmicDerivative.approximation`, computed cutoff and clocks).

The error `1/2^r` is explicit; since `a/b ≥ 1 + 1/b`, the denominator `b` plays the role of the
width `W` of the region `Re s ≥ 1 + 1/W` of absolute convergence. Nothing is assumed beyond the
hypotheses in each signature.
-/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.StageOneOverlapLogDerivative

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianNamedDifference (negative_distance)
open GaussianNameEquivalence (point_at_later)
open GaussianRationalDistanceOrder (distance_symmetric)
open GaussianRationalHorner (qmul qmul_canonical)
open GaussianRationalMetric (distanceBounded qnegative)
open GaussianRationalQuotientPerturbation (quotient quotient_distance)
open GaussianRationalReciprocal (bounded_negative)
open GaussianRationalWeightedApartness (lower_after_relative_error)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (count)
open PrimeRemainderRetainedDerivativeAlignment (derivativeStage)
open PrimeRemainderRetainedDerivativeClock (logPrecision)
open StageOneOverlapChart (derivative value_against_name vertex)
open StageOneOverlapDerivative (derivative_against_log_name)
open RawCharacterFractionalLogName (data nameF source)
open RawCharacterFractionalLogTail (strideBudget)
open RetainedEulerFixedGapQuotientBudget (costCap cost_le_cap)
open RetainedEulerLogarithmicDerivative (cost quotientData quotientF quotient_pointCN sampled_quotient)
open RetainedFractionalNameInverse (denominator_positive sample_lower)
open RetainedMobiusRightStripLower (denominatorLinear)
open RetainedTaylorEvaluationName (clock scheduled)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `P'/P` of the retained Taylor polynomial at the complex vertex. -/
def logDerivative (q o J k a b H j : PTm n) : PTm n :=
  quotient (derivative q o J k a b H j) (scheduled q o J k (vertex J a b H j))

def divisor (b : PTm n) : PTm n := two*denominatorLinear b

def logNorm (b : PTm n) : PTm n := two*strideBudget one b

def perturbationCost (b : PTm n) : PTm n :=
  num 32*divisor b+logNorm b*(two*divisor b*divisor b*num 3)

/-- The comparison charge, uniform in the ordinate and in the character index. -/
def comparisonCost (b : PTm n) : PTm n :=
  perturbationCost b+costCap b b+two+num 6*divisor b

def workingPrecision (r b : PTm n) : PTm n :=
  r+binaryLength (comparisonCost b)

/-- The precision of the progression quotient name. -/
def progressionPrecision (r b : PTm n) : PTm n :=
  logPrecision (workingPrecision r b)

/-- The Taylor stage. -/
def taylorStage (r q J b : PTm n) : PTm n :=
  derivativeStage (workingPrecision r b) q J b+clock (progressionPrecision r b)

/-- The sign-adjusted Taylor logarithmic derivative agrees with the strict-right progression
quotient at the complex point `a/b + i·(j − b·H)/b`. -/
theorem logarithmic_derivative_against_progression (r q o J k t a b H j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q)) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] lt b a) (h3 : Γ ⊢[PRAAx] le a (num 3*b))
    (hj : Γ ⊢[PRAAx] le j (two*(b*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hk : Γ ⊢[PRAAx] le (taylorStage r q J b) k)
    (ht : Γ ⊢[PRAAx] le (progressionPrecision r b) t) :
    Γ ⊢[PRAAx] distanceBounded (qnegative (logDerivative q o J k a b H j))
      (ap2 quotientF t (quotientData q o a b j (b*H) b)) one (unit r) := by
  let B := divisor b
  let M := logNorm b
  let Q := perturbationCost b
  let A := comparisonCost b
  let p := workingPrecision r b
  let s := progressionPrecision r b
  let U := unit s
  let T := scheduled q o J k (vertex J a b H j)
  let dT := derivative q o J k a b H j
  let V := ap2 nameF s (data q o a b j (b*H) b zero)
  let dV := ap2 nameF s (data q o a b j (b*H) b one)
  let y := quotientData q o a b j (b*H) b
  have hs : Γ ⊢[PRAAx] source q o a b b := .andI hq (.andI ho (.andI hb (.andI ha hb)))
  have hB : Γ ⊢[PRAAx] le one B := by ipra_metric_pos with [denominator_positive b] using [B, divisor]
  have h2B : Γ ⊢[PRAAx] le one (two*B) := by ipra_metric_pos
  have hU : Γ ⊢[PRAAx] le one U := unit_positive s
  have payA : Γ ⊢[PRAAx] le (A*unit r) U :=
    le_trans (le_congr (mul_comm (unit r) A) (pw_add two r (binaryLength A)).eqSymm
      (mul_le_mul_left (unit r) (binary_length_correct A).andE₁)) (unit_monotone (le_add_right _ _))
  have pay : Γ ⊢[PRAAx] le (num 6*B) U := by
    ipra_le! with [payA, mul_le_mul_left (comparisonCost b) (unit_positive (Γ := Γ) r)] using [A, comparisonCost, B]
  have smallB : Γ ⊢[PRAAx] le B U := by ipra_le!
  have gap : Γ ⊢[PRAAx] RawCharacterDyadicRate.gap b a b :=
    .andI (by ipra_le!) (by ipra_le! with [mul_le_mul_left b ha])
  have floorV : Γ ⊢[PRAAx] GaussianRationalLowerBounds.lower V one B :=
    sample_lower s q o a b j (b*H) b b hs hb gap smallB
  have value := value_against_name s k q o J a b H j hq ho hb ha (by ipra_le!) hj hH
    (le_trans (le_add_left _ _) hk)
  have floorT : Γ ⊢[PRAAx] GaussianRationalLowerBounds.lower T one (two*B) :=
    lower_after_relative_error V T one B one hB (le_refl _) floorV
      (by ipra_radius_mono (distance_symmetric _ _ _ _ hU value))
  have unitScale : Γ ⊢[PRAAx] U ≐ unit p * num 16 := by ipra_pow_eq using [U, s, logPrecision, unit]
  have derivErr : Γ ⊢[PRAAx] distanceBounded dT (qnegative dV) (num 16) U := by
    ipra_radius_mono (derivative_against_log_name p q o J k a b H j hq ho hb ha h3 hj hH
      (le_trans (le_add_right _ _) hk)) with [unitScale]
  have linked : Γ ⊢[PRAAx] distanceBounded (qnegative (logDerivative q o J k a b H j))
      (qmul dV (GaussianRationalReciprocal.reciprocal V)) Q U := by
    ipra_dist_congr (negative_distance _ _ _ _ hU (quotient_distance dT (qnegative dV) T V (num 16) (num 3)
      (two*B) B M U h2B hB hU floorT floorV (bounded_negative _ _ _ (le_refl _)
        (RetainedVaryingEulerNamedReadback.logarithmic_name_bound s q o a b j (b*H) b hs))
      derivErr value)) using [Q, perturbationCost]
    ipra_gauss_eq with [qmul_canonical dV (GaussianRationalReciprocal.reciprocal V)] using [quotient]
  have hcap : Γ ⊢[PRAAx] le (cost q o a b j (b*H) b) (costCap b b) := cost_le_cap q o a b b j (b*H) b hs hb gap
  have room : Γ ⊢[PRAAx] le (Q+(cost q o a b j (b*H) b+two)) A := by ipra_le! with [hcap] using [A, Q, comparisonCost]
  ipra_metric_chain [linked, sampled_quotient s q o a b j (b*H) b hs smallB,
      point_at_later quotientF y s t (quotient_pointCN q o a b j (b*H) b hs) ht]
    with [payA, mul_le_mul_right (unit r) room]

/-- The same Taylor quantity against a literal finite prime-power sum
`Σ_{p^ν ≤ X} χ(p^ν) log p · p^{-νs}` with computed cutoff and clocks, within `2/2^r`. -/
theorem logarithmic_derivative_against_euler_head (r q o J k a b H j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q)) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] lt b a) (h3 : Γ ⊢[PRAAx] le a (num 3*b))
    (hj : Γ ⊢[PRAAx] le j (two*(b*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hk : Γ ⊢[PRAAx] le (taylorStage r q J b) k) :
    Γ ⊢[PRAAx] distanceBounded (qnegative (logDerivative q o J k a b H j))
      (RetainedEulerLogarithmicDerivative.approximation q o a b j (b*H) b (progressionPrecision r b) (unit r))
      two (unit r) := by
  let s₀ := progressionPrecision r b
  let t := RetainedEulerLogarithmicDerivative.clock q o a b j (b*H) b s₀ (unit r)
  have hU := unit_positive (Γ := Γ) r
  ipra_metric_chain
    [logarithmic_derivative_against_progression r q o J k t a b H j hq ho hb ha h3 hj hH hk
      (RetainedEulerLogarithmicDerivative.clock_later q o a b j (b*H) b s₀ (unit r)),
     RetainedEulerLogarithmicDerivative.approximation_at
      q o a b j (b*H) b s₀ (unit r) (.andI hq (.andI ho (.andI hb (.andI ha hb)))) hU]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.StageOneOverlapLogDerivative
