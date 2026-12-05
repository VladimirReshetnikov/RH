import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedVaryingEulerLogQuotient
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedEulerLogarithmicDerivative
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRealMeanRows

/-! The finite retained Euler prefixes occurring in the switched
zeroth-order character mean approximate the very same quotient name
used by the original real mean. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderFiniteEulerRetainedName

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA (shiftBody inst2_shiftBody)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same)
open GaussianRationalFiniteSum (sum sum_canonical)
open GaussianRationalHorner (qmul_canonical canonical_congr)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalReciprocal (power_zero qone)
open GaussianRationalReconstruction (qsub_zero_right)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianReciprocalHorner (qmul_one_right)
open PrimeRemainderRealMeanRows (retained)
open RetainedEulerLogarithmicDerivative (costAtGap sampled_quotient_at_gap)
open RetainedMobiusRightStripLower (denominatorLinear)
open RetainedVaryingEulerCutoff (eulerBody)
open RetainedVaryingEulerCutoffClock (cutoffClock)
open RetainedVaryingEulerLogCutoff (orderData subst_orderData weightedBody weighted_body_at)
open RetainedVaryingEulerLogQuotient (euler_moment_against_refined_quotient_at_gap)
open RetainedVaryingEulerLogRecurrence (factorError nameData namedClock namedCutoff namedOrderBody)
open RetainedVaryingEulerProduct (eulerHead)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem order_zero (q o c l K p a b u v den X : PTm n) :
    let x := RetainedVaryingEulerCutoff.data q o c l K p a b u v den
    Γ ⊢[PRAAx] sum (shiftBody (weightedBody true eulerBody)) X (orderData l zero zero x) ≐
      eulerHead q o c l K p a b u v den X := by
  intro x
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ X _ _ (.allI (.impI ?_))
  let i : PTm (n+1) := var 0
  let N := succ i
  let t := Syn.shift x
  let f := inst2 eulerBody N t
  let Δ := lt i (Syn.shift X)::Γ.map Fm.shift
  have read := weighted_body_at (Γ := Δ) true eulerBody (Syn.shift l) zero zero t N
  have rt := RetainedVaryingEulerCutoff.euler_body_at (Γ := Δ) (Syn.shift q) (Syn.shift o) (Syn.shift c)
    (Syn.shift l) (Syn.shift K) (Syn.shift p) (Syn.shift a) (Syn.shift b) (Syn.shift u) (Syn.shift v) (Syn.shift den) N
  have r : Δ ⊢[PRAAx] f ≐ RetainedVaryingEulerCoefficient.eulerTerm (Syn.shift q) (Syn.shift o) (Syn.shift c)
      (Syn.shift l) (Syn.shift K) (Syn.shift p) (Syn.shift a) (Syn.shift b) (Syn.shift u) (Syn.shift v) (Syn.shift den) N := by
    simpa only [f,t,x,Syn.shift,RetainedVaryingEulerCutoff.subst_data] using rt
  have canon : Δ ⊢[PRAAx] GaussianRationalHorner.canonical f := canonical_congr r (qmul_canonical _ _)
  have drop : Δ ⊢[PRAAx] GaussianRationalHorner.qmul (GaussianRationalReciprocal.power
      (ComplexPhase.logSample (Syn.shift l) N) zero) f ≐ f :=
    (qmul_congr (power_zero _) (.eqRefl _)).eqTrans ((qmul_commutative qone f).eqTrans (qmul_one_right _ canon))
  simpa only [i,N,t,f,Δ,Syn.shift,subst_orderData,inst2_shiftBody,PTm.subst_zero] using read.eqTrans drop

/-- The error budget at a variable rate is independent of the terminal cutoff and observation clocks. -/
def rowErrorAtGap (q j a b gapDen : PTm n) : PTm n :=
  (two*denominatorLinear b)*(succ zero*factorError gapDen zero+two)+costAtGap q j a b gapDen zero zero b

ipra_subst rowErrorAtGap [RetainedVaryingEulerLogRecurrence.subst_factorError,RetainedEulerLogarithmicDerivative.costAtGap,
  RetainedFractionalNameInverse.witness,RetainedMobiusRightStripLower.denominatorLinear,GaussianDyadicPrefixBounds.subst_capLinear,
  GaussianNameReciprocal.subst_R,GaussianNameReciprocal.subst_modulus,GaussianNameReciprocal.subst_nameData,
  GaussianNameArithmetic.subst_multiplyModulus,RawCharacterFractionalLogTail.subst_strideBudget,RawCharacterFractionalLogName.subst_data,
  GaussianRootSchedule.subst_binaryLength,PTm.subst_num,PTm.subst_succ,PTm.subst_zero,one,two]

def rowErrorAtRate (q j a b : PTm n) : PTm n := rowErrorAtGap q j a b b

ipra_subst rowErrorAtRate [subst_rowErrorAtGap]

def rowError (q j b : PTm n) : PTm n := rowErrorAtRate q j (succ b) b

ipra_subst rowError [subst_rowErrorAtRate,PTm.subst_succ]

/-- Any later admissible common cutoff and clock for the zeroth retained
Euler prefix compare it with its original quotient sample at a variable rate. -/
theorem retained_head_against_quotient_at_gap (s q j a b gapDen floor X p : PTm n)
    (hs : Γ ⊢[PRAAx] RawCharacterFractionalLogName.source q j a b b)
    (hg : Γ ⊢[PRAAx] le one gapDen) (hgb : Γ ⊢[PRAAx] le gapDen b)
    (hgap : Γ ⊢[PRAAx] RawCharacterDyadicRate.gap gapDen a b)
    (hX : Γ ⊢[PRAAx] le (namedCutoff s gapDen zero) X)
    (hp : Γ ⊢[PRAAx] le (namedClock s X b zero) p)
    (hPrec : Γ ⊢[PRAAx] le (two*denominatorLinear b) (unit s)) :
    let K := cutoffClock X (floor+p) p a b zero zero b
    Γ ⊢[PRAAx] distanceBounded (eulerHead q j (p+num 552) p K p a b zero zero b X)
      (ap2 RetainedEulerLogarithmicDerivative.quotientF s
        (RetainedEulerLogarithmicDerivative.quotientData q j a b zero zero b))
      (rowErrorAtGap q j a b gapDen) (unit s) := by
  intro K
  let c := p+num 552
  let x := RetainedVaryingEulerCutoff.data q j c p K p a b zero zero b
  let y := RawCharacterFractionalLogName.data q j a b zero zero b one
  let z := RawCharacterFractionalLogName.data q j a b zero zero b zero
  let U := ap2 RawCharacterFractionalLogName.nameF s y
  let V := ap2 RawCharacterFractionalLogName.nameF s z
  let H := sum (shiftBody (weightedBody true eulerBody)) X (orderData p zero zero x)
  let S := sum namedOrderBody zero (pairT X (pairT (RetainedVaryingEulerLogCutoff.cutoffData p zero x)
    (nameData s q j a b zero zero b)))
  have Ucan : Γ ⊢[PRAAx] GaussianRationalHorner.canonical U :=
    canonical_congr (RawCharacterFractionalLogName.sample_at s q j a b zero zero b one) (sum_canonical _ _ _)
  have drop : Γ ⊢[PRAAx] quotient (GaussianRationalMetric.qsub U S) V ≐ quotient U V :=
    qmul_congr ((qsub_congr (.eqRefl U) (GaussianRationalFiniteSum.sum_zero _ _)).eqTrans (qsub_zero_right U Ucan)) (.eqRefl _)
  have finite := euler_moment_against_refined_quotient_at_gap s q j a b gapDen zero zero b floor X zero p hs hg hgb hgap hX hp hPrec
  have read := distance_congr (order_zero q j c p K p a b zero zero b X) drop (.eqRefl _) (.eqRefl _) finite
  have named := sampled_quotient_at_gap s q j a b gapDen zero zero b hs hg hgap hPrec
  exact distance_triangle_same _ _ _ _ _ _ (unit_positive s) read named

/-- Any later admissible common cutoff and clock for the zeroth retained
Euler prefix compare it with its original quotient sample at a variable rate. -/
theorem retained_head_against_quotient (s q j a b floor X p : PTm n)
    (hs : Γ ⊢[PRAAx] RawCharacterFractionalLogName.source q j a b b)
    (hX : Γ ⊢[PRAAx] le (namedCutoff s b zero) X)
    (hp : Γ ⊢[PRAAx] le (namedClock s X b zero) p)
    (hPrec : Γ ⊢[PRAAx] le (two*denominatorLinear b) (unit s)) :
    let K := cutoffClock X (floor+p) p a b zero zero b
    Γ ⊢[PRAAx] distanceBounded (eulerHead q j (p+num 552) p K p a b zero zero b X)
      (ap2 RetainedEulerLogarithmicDerivative.quotientF s
        (RetainedEulerLogarithmicDerivative.quotientData q j a b zero zero b))
      (rowErrorAtRate q j a b) (unit s) := by
  have ha := hs.andE₂.andE₂.andE₂.andE₁
  have hgap : Γ ⊢[PRAAx] RawCharacterDyadicRate.gap b a b :=
    .andI (le_trans (le_succ_self b) ha) (le_congr (mul_comm b (succ b)) (.eqRefl _) (mul_le_mul_left b ha))
  exact retained_head_against_quotient_at_gap s q j a b b floor X p hs
    hs.andE₂.andE₂.andE₁ (le_refl _) hgap hX hp hPrec

/-- Any later admissible common cutoff and clock for the zeroth retained
Euler prefix compare it with its original quotient sample. -/
theorem retained_head_against_name (s q j b floor X p : PTm n)
    (hs : Γ ⊢[PRAAx] RawCharacterFractionalLogName.source q j (succ b) b b)
    (hX : Γ ⊢[PRAAx] le (namedCutoff s b zero) X)
    (hp : Γ ⊢[PRAAx] le (namedClock s X b zero) p)
    (hPrec : Γ ⊢[PRAAx] le (two*denominatorLinear b) (unit s)) :
    let K := cutoffClock X (floor+p) p (succ b) b zero zero b
    Γ ⊢[PRAAx] distanceBounded (eulerHead q j (p+num 552) p K p (succ b) b zero zero b X)
      (retained s q j b one) (rowError q j b) (unit s) := by
  intro K
  let a := succ b
  have near := retained_head_against_quotient s q j a b floor X p hs hX hp hPrec
  have sameData : Γ ⊢[PRAAx] RetainedEulerLogarithmicDerivative.quotientData q j a b zero zero b ≐
      RetainedEulerLogarithmicDerivative.quotientData q j (b+one) b zero zero b := by
    ipra_congr (RetainedEulerLogarithmicDerivative.quotientData (var 0) (var 1) (var 2) (var 3)
      (var 4) (var 5) (var 6) : PTm 7)
      with [.eqRefl q,.eqRefl j,succ_eq_add_one b,.eqRefl b,.eqRefl zero,.eqRefl zero,.eqRefl b]
      using [RetainedEulerLogarithmicDerivative.quotientData,GaussianNameArithmetic.subst_multiplyData,
        GaussianNameReciprocal.subst_nameData,RawCharacterFractionalLogName.subst_data,RetainedFractionalNameInverse.witness,
        RetainedMobiusRightStripLower.denominatorLinear,GaussianDyadicPrefixBounds.subst_capLinear,
        GaussianRootSchedule.subst_binaryLength,PTm.subst_num,PTm.subst_zero,PTm.subst_succ,PTm.subst_add,PTm.subst_mul,one,two]
  have same : Γ ⊢[PRAAx] ap2 RetainedEulerLogarithmicDerivative.quotientF s
      (RetainedEulerLogarithmicDerivative.quotientData q j a b zero zero b) ≐ retained s q j b one :=
    congrAp2 _ (.eqRefl _) sameData
  exact distance_congr (.eqRefl _) same (.eqRefl _) (.eqRefl _) near

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderFiniteEulerRetainedName
