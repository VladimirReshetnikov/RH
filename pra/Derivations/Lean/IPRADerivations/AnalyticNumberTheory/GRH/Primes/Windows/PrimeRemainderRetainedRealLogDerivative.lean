import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRetainedDerivativeAlignment
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedEulerLogarithmicDerivative
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalWeightedApartness
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianDeterminantSignTransport

/-! The original retained Taylor logarithmic derivative agrees with the
original strict-right progression quotient at independent later observations. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRetainedRealLogDerivative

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
open PrimeRemainderRetainedDerivativeAlignment (derivativeStage derivative_against_log_name)
open PrimeRemainderRetainedDerivativeClock (logPrecision)
open PrimeRemainderRetainedRealChart (derivative value_against_name vertex)
open RawCharacterFractionalLogName (data nameF source)
open RawCharacterFractionalLogTail (strideBudget)
open RetainedEulerLogarithmicDerivative (cost quotientData quotientF quotient_pointCN sampled_quotient)
open RetainedFractionalNameInverse (denominator_positive sample_lower)
open RetainedMobiusRightStripLower (denominatorLinear)
open RetainedTaylorEvaluationName (clock scheduled)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def logDerivative (q o J k a b : PTm n) : PTm n :=
  quotient (derivative q o J k a b) (scheduled q o J k (vertex J a b))

theorem subst_logDerivative {m : ℕ} (σ : Fin n → PTm m) (q o J k a b : PTm n) :
    Syn.subst σ (logDerivative q o J k a b) =
      logDerivative (Syn.subst σ q) (Syn.subst σ o) (Syn.subst σ J) (Syn.subst σ k) (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [logDerivative,GaussianRationalQuotientPerturbation.subst_quotient,derivative,
    RetainedTaylorEvaluationName.subst_scheduled,PrimeRemainderRetainedRealChart.subst_vertex,
    RetainedTaylorHornerRefinement.subst_tableAt,QuarticTaylorBudgets.subst_coefficientPrecisionFor,
    GaussianRationalHornerDerivative.subst_evaluate]

private def divisor (b : PTm n) : PTm n := two*denominatorLinear b

private def logNorm (b : PTm n) : PTm n := two*strideBudget one b

private def perturbationCost (b : PTm n) : PTm n :=
  num 32*divisor b+logNorm b*(two*divisor b*divisor b*num 3)

private def comparisonCost (q o a b : PTm n) : PTm n :=
  perturbationCost b+cost q o a b zero zero b+two+num 6*divisor b

private def workingPrecision (r q o a b : PTm n) : PTm n :=
  r+binaryLength (comparisonCost q o a b)

def progressionPrecision (r q o a b : PTm n) : PTm n :=
  logPrecision (workingPrecision r q o a b)

def taylorStage (r q o J a b : PTm n) : PTm n :=
  derivativeStage (workingPrecision r q o a b) q J b+clock (progressionPrecision r q o a b)

private theorem subst_working_precision {m : ℕ} (σ : Fin n → PTm m) (r q o a b : PTm n) :
    Syn.subst σ (workingPrecision r q o a b) =
      workingPrecision (Syn.subst σ r) (Syn.subst σ q) (Syn.subst σ o) (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [workingPrecision,comparisonCost,perturbationCost,divisor,logNorm,cost,
    RetainedEulerLogarithmicDerivative.costAtGap,
    RetainedFractionalNameInverse.witness,RetainedMobiusRightStripLower.denominatorLinear,
    GaussianDyadicPrefixBounds.subst_capLinear,GaussianRootSchedule.subst_binaryLength,GaussianNameReciprocal.subst_R,
    GaussianNameReciprocal.subst_modulus,GaussianNameReciprocal.subst_nameData,GaussianNameArithmetic.subst_multiplyModulus,
    RawCharacterFractionalLogName.subst_data,RawCharacterFractionalLogTail.subst_strideBudget,
    one,two,PTm.subst_mul,PTm.subst_add,PTm.subst_succ,PTm.subst_zero,PTm.subst_num]

theorem subst_progressionPrecision {m : ℕ} (σ : Fin n → PTm m) (r q o a b : PTm n) :
    Syn.subst σ (progressionPrecision r q o a b) =
      progressionPrecision (Syn.subst σ r) (Syn.subst σ q) (Syn.subst σ o) (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [progressionPrecision,logPrecision,subst_working_precision,PTm.subst_add,PTm.subst_num]

theorem subst_taylorStage {m : ℕ} (σ : Fin n → PTm m) (r q o J a b : PTm n) :
    Syn.subst σ (taylorStage r q o J a b) =
      taylorStage (Syn.subst σ r) (Syn.subst σ q) (Syn.subst σ o) (Syn.subst σ J) (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [taylorStage,derivativeStage,RetainedTaylorEvaluationName.subst_clock,
    PrimeRemainderRetainedDerivativeClock.valuePrecision,PrimeRemainderRetainedDerivativeClock.stepExponent,
    PrimeRemainderRetainedDerivativeClock.height,PrimeRemainderRetainedDerivativeClock.halfHeight,
    PrimeRemainderRetainedDerivativeClock.tailOffset,PrimeRemainderRetainedDerivativeClock.rate,
    PrimeRemainderRetainedRealChart.stepCost,RetainedTaylorDegreeBudget.subst_magnitude,
    RetainedTaylorDegreeBudget.subst_outerNumerator,
    subst_working_precision,subst_progressionPrecision,GaussianRootSchedule.subst_binaryLength,
    RawCharacterFractionalLogName.subst_tailIndex,logPrecision,one,two,
    PTm.subst_add,PTm.subst_mul,PTm.subst_num,PTm.subst_succ,PTm.subst_zero]

/-- The sign-adjusted Taylor logarithmic derivative agrees with the
strict-right progression quotient. Both stages may be chosen independently. -/
theorem logarithmic_derivative_against_progression (r q o J k t a b : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q)) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] lt b a) (h3 : Γ ⊢[PRAAx] le a (num 3*b))
    (hk : Γ ⊢[PRAAx] le (taylorStage r q o J a b) k)
    (ht : Γ ⊢[PRAAx] le (progressionPrecision r q o a b) t) :
    Γ ⊢[PRAAx] distanceBounded (qnegative (logDerivative q o J k a b))
      (ap2 quotientF t (quotientData q o a b zero zero b)) one (unit r) := by
  let B := divisor b
  let M := logNorm b
  let C := cost q o a b zero zero b
  let Q := perturbationCost b
  let A := comparisonCost q o a b
  let p := workingPrecision r q o a b
  let s := progressionPrecision r q o a b
  let U := unit s
  let T := scheduled q o J k (vertex J a b)
  let dT := derivative q o J k a b
  let V := ap2 nameF s (data q o a b zero zero b zero)
  let dV := ap2 nameF s (data q o a b zero zero b one)
  let y := quotientData q o a b zero zero b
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
    sample_lower s q o a b zero zero b b hs hb gap smallB
  have hkV : Γ ⊢[PRAAx] le (clock s) k := le_trans (le_add_left _ _) hk
  have hkD : Γ ⊢[PRAAx] le (derivativeStage p q J b) k := le_trans (le_add_right _ _) hk
  have value := value_against_name s k q o J a b hq ho hb ha
    (le_trans h3 (mul_le_mul_right b (le_succ_self (num 3)))) hkV
  have floorStep :=
    distance_radius_mono T V (num 3) U one (two*B) hU h2B
      (le_congr (by ipra_ring) (one_mul _).eqSymm pay) value
  have floorT : Γ ⊢[PRAAx] GaussianRationalLowerBounds.lower T one (two*B) :=
    lower_after_relative_error V T one B one hB (le_refl _) floorV
      (distance_congr (.eqRefl _) (.eqRefl _) (one_mul one).eqSymm (.eqRefl _)
        (distance_symmetric _ _ _ _ h2B floorStep))
  have rawDer := derivative_against_log_name p q o J k a b hq ho hb ha h3 hkD
  have unitScale : Γ ⊢[PRAAx] U ≐ num 16*unit p :=
    (pw_add two p (num 4)).eqTrans ((congrMul (.eqRefl _) (pw_numeral 2 4)).eqTrans (mul_comm _ _))
  have derivErr := distance_radius_mono dT (qnegative dV) one (unit p) (num 16) U (unit_positive p) hU
    (le_congr (one_mul U).eqSymm (.eqRefl _) (le_of_eq_add (d := zero) (unitScale.eqSymm.eqTrans (by ipra_ring)))) rawDer
  have norm : Γ ⊢[PRAAx] bounded (qnegative dV) M one :=
    bounded_negative _ _ _ (le_refl _) (RetainedVaryingEulerNamedReadback.logarithmic_name_bound s q o a b zero zero b hs)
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
  have direct := sampled_quotient s q o a b zero zero b hs smallB
  have lateName := point_at_later quotientF y s t (quotient_pointCN q o a b zero zero b hs) ht
  have all := distance_triangle_same _ _ _ _ _ _ hU linked
    (distance_triangle_same _ _ _ _ _ _ hU direct (distance_symmetric _ _ _ _ hU lateName))
  have payment : Γ ⊢[PRAAx] le ((Q+(C+two))*unit r) (one*U) := by
    have room : Γ ⊢[PRAAx] le (Q+(C+two)) A :=
      le_of_eq_add (d := num 6*B) (by dsimp only [A,Q,C,B,comparisonCost]; ipra_ring)
    exact le_congr (.eqRefl _) (one_mul _).eqSymm (le_trans (mul_le_mul_right (unit r) room) payA)
  exact distance_radius_mono _ _ _ _ one (unit r) hU (unit_positive r) payment all

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRetainedRealLogDerivative
