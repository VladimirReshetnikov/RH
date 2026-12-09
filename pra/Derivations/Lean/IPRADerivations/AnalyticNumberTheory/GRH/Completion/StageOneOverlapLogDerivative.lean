import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRetainedRealLogDerivative
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedEulerFixedGapQuotientBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.StageOneOverlapDerivative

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
open GaussianDeterminantSignTransport (negative_involution)
open GaussianExponentialReference (unit_monotone)
open GaussianInverseBinomialRows (negative_congr negative_product)
open GaussianNamedDifference (negative_distance)
open GaussianNameEquivalence (point_at_later)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalHorner (positive_product qmul_canonical)
open GaussianRationalMetric (bounded distanceBounded qnegative)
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
  let C := cost q o a b j (b*H) b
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
  have hs : Γ ⊢[PRAAx] source q o a b b :=
    .andI hq (.andI ho (.andI hb (.andI ha hb)))
  have hB : Γ ⊢[PRAAx] le one B := positive_product _ _ Common.one_le_two (denominator_positive b)
  have h2B := positive_product _ _ Common.one_le_two hB
  have hU : Γ ⊢[PRAAx] le one U := unit_positive s
  have late : Γ ⊢[PRAAx] le p s := le_add_right _ _
  have payA : Γ ⊢[PRAAx] le (A*unit r) U :=
    le_trans (le_congr (mul_comm (unit r) A) (pw_add two r (binaryLength A)).eqSymm
      (mul_le_mul_left (unit r) (binary_length_correct A).andE₁)) (unit_monotone late)
  have pay : Γ ⊢[PRAAx] le (num 6*B) U :=
    le_trans (le_add_left _ _) (le_trans (le_congr (Common.mul_one_right A) (.eqRefl _)
      (mul_le_mul_left A (unit_positive r))) payA)
  have smallB : Γ ⊢[PRAAx] le B U := le_trans
    (le_congr (one_mul B) (.eqRefl _) (mul_le_mul_right B (Common.one_le_succ (num 5)))) pay
  have gap : Γ ⊢[PRAAx] RawCharacterDyadicRate.gap b a b :=
    .andI (le_of_lt ha) (le_congr (mul_comm b (succ b)) (.eqRefl _) (mul_le_mul_left b ha))
  have floorV : Γ ⊢[PRAAx] GaussianRationalLowerBounds.lower V one B :=
    sample_lower s q o a b j (b*H) b b hs hb gap smallB
  have hkV : Γ ⊢[PRAAx] le (clock s) k := le_trans (le_add_left _ _) hk
  have hkD : Γ ⊢[PRAAx] le (derivativeStage p q J b) k := le_trans (le_add_right _ _) hk
  have value := value_against_name s k q o J a b H j hq ho hb ha
    (le_trans h3 (mul_le_mul_right b (le_succ_self (num 3)))) hj hH hkV
  have floorStep :=
    distance_radius_mono T V (num 3) U one (two*B) hU h2B
      (le_congr (by ipra_ring) (one_mul _).eqSymm pay) value
  have floorT : Γ ⊢[PRAAx] GaussianRationalLowerBounds.lower T one (two*B) :=
    lower_after_relative_error V T one B one hB (le_refl _) floorV
      (distance_congr (.eqRefl _) (.eqRefl _) (one_mul one).eqSymm (.eqRefl _)
        (distance_symmetric _ _ _ _ h2B floorStep))
  have rawDer := derivative_against_log_name p q o J k a b H j hq ho hb ha h3 hj hH hkD
  have unitScale : Γ ⊢[PRAAx] U ≐ num 16*unit p :=
    (pw_add two p (num 4)).eqTrans ((congrMul (.eqRefl _) (pw_numeral 2 4)).eqTrans (mul_comm _ _))
  have derivErr := distance_radius_mono dT (qnegative dV) one (unit p) (num 16) U (unit_positive p) hU
    (le_congr (one_mul U).eqSymm (.eqRefl _) (le_of_eq_add (d := zero) (unitScale.eqSymm.eqTrans (by ipra_ring)))) rawDer
  have norm : Γ ⊢[PRAAx] bounded (qnegative dV) M one :=
    bounded_negative _ _ _ (le_refl _) (RetainedVaryingEulerNamedReadback.logarithmic_name_bound s q o a b j (b*H) b hs)
  have compared := quotient_distance dT (qnegative dV) T V (num 16) (num 3) (two*B) B M U h2B hB hU
    floorT floorV norm derivErr value
  have negate : Γ ⊢[PRAAx] qnegative (quotient (qnegative dV) V) ≐ quotient dV V :=
    (negative_congr (negative_product dV (GaussianRationalReciprocal.reciprocal V)).eqSymm).eqTrans
      (negative_involution _ (qmul_canonical _ _))
  have qr : Γ ⊢[PRAAx] num 16*(two*B)+M*(two*B*B*num 3) ≐ Q := by
    change Γ ⊢[PRAAx] num 16*(two*B)+M*(two*B*B*num 3) ≐ num 32*B+M*(two*B*B*num 3)
    ipra_ring
  have linked := distance_congr (.eqRefl _) negate qr (.eqRefl _)
    (negative_distance _ _ _ _ hU compared)
  have direct := sampled_quotient s q o a b j (b*H) b hs smallB
  have lateName := point_at_later quotientF y s t (quotient_pointCN q o a b j (b*H) b hs) ht
  have all := distance_triangle_same _ _ _ _ _ _ hU linked
    (distance_triangle_same _ _ _ _ _ _ hU direct (distance_symmetric _ _ _ _ hU lateName))
  have capped : Γ ⊢[PRAAx] le C (costCap b b) := cost_le_cap q o a b b j (b*H) b hs hb gap
  have payment : Γ ⊢[PRAAx] le ((Q+(C+two))*unit r) (one*U) := by
    have room : Γ ⊢[PRAAx] le (Q+(C+two)) A :=
      le_trans (add_le_add_left Q (add_le_add_right two capped))
        (le_of_eq_add (d := num 6*B) (by dsimp only [A,Q,B,comparisonCost]; ipra_ring))
    exact le_congr (.eqRefl _) (one_mul _).eqSymm (le_trans (mul_le_mul_right (unit r) room) payA)
  exact distance_radius_mono _ _ _ _ one (unit r) hU (unit_positive r) payment all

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
  have hs : Γ ⊢[PRAAx] source q o a b b := .andI hq (.andI ho (.andI hb (.andI ha hb)))
  have hU := unit_positive (Γ := Γ) r
  have taylor := logarithmic_derivative_against_progression r q o J k t a b H j hq ho hb ha h3 hj hH hk
    (RetainedEulerLogarithmicDerivative.clock_later q o a b j (b*H) b s₀ (unit r))
  have euler := RetainedEulerLogarithmicDerivative.approximation_at q o a b j (b*H) b s₀ (unit r) hs hU
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hU taylor (distance_symmetric _ _ _ _ hU euler))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.StageOneOverlapLogDerivative
