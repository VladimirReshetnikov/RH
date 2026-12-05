import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.PrincipalNonzeroCorrectionLower
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.RetainedEulerCenterReadback
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.NonrealEulerDirectShift
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.NonrealEulerCorrectionCap

/-! At a nonzero original ordinate, the squared-character branch may be
principal. The two actual principal corrections then have rational
reciprocals whose sizes pay the pole and square branches of the finite
Euler center estimate. Its remaining input is the joint finite prime
factor bound for the character and its doubled phase. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalSquareCenter

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalLowerBounds (lower inverse_bound reciprocal_identity_of_lower)
open GaussianRationalHorner (qmul canonical canonical_congr positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (reciprocal qone bound_congr)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRootSchedule (binaryLength binary_length_correct)
open RawCharacterFractionalLogName (tailIndex)
open RawCharacterFractionalLogTail (stage)
open GeneratedExponentTables (count)
open NonrealEulerCorrectionCap (commonWeightClock)
open LeanProofs.IPRA.Foundations.DemandClosure (maximum maximum_left maximum_right)
open PrincipalFactorialEulerProduct (target minimum)
open PrincipalNonzeroCorrectionLower (cap)
open NonrealEulerApproximateCenterPayment (shiftDenominator)
open NonrealEulerCenterPayment (eulerCombination)
open FactorialLevelEulerProduct (modulus)
open PrincipalPrimeFactorTable (clocks)
open RetainedEulerCenterReadback (lipschitz center correction shifted branchFloor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def squareCap (q J H R : PTm n) := two*cap q J (two*H) R
def stepDen (q J J' H R : PTm n) := shiftDenominator (num 12) (lipschitz q J) (squareCap q J' H R)
/-- Use the direct fourth-power shift with the compact coefficient
bound, or the original cubed shift with the mass bound. -/
def factorCap (compact : Bool) (q J H R : PTm n) :=
  if compact then two*PrincipalNonzeroCorrectionLower.compactCap q J (two*H) R else squareCap q J H R

def shift (compact : Bool) (q J J' H R : PTm n) :=
  if compact then NonrealEulerDirectShift.denominator (num 12) (lipschitz q J) (factorCap true q J' H R)
  else stepDen q J J' H R

theorem shift_positive (compact : Bool) (q J J' H R : PTm n) : Γ ⊢[PRAAx] le one (shift compact q J J' H R) := by
  cases compact
  · exact pw_one_le (Common.one_le_succ _) _
  · exact Common.one_le_succ _

private theorem payment (compact : Bool) (q J J' H R : PTm n) :
    Γ ⊢[PRAAx] lt (NonrealEulerCenterPayment.requiredDenominator (num 12*lipschitz q J) (factorCap compact q J' H R*two))
      (shift compact q J J' H R) := by
  cases compact
  · exact NonrealEulerCenterPayment.cube_scale_pays _ _
  · exact le_refl _

def observationFloor (M q o S H j E : PTm n) :=
  binaryLength (two*E)+branchFloor (num 14) M q o S H j E

private theorem inverse_unit (u D : PTm n) (hD : Γ ⊢[PRAAx] le one D) (hu : Γ ⊢[PRAAx] lower u one D) :
    Γ ⊢[PRAAx] distanceBounded (qmul (reciprocal u) u) qone (num 7) (unit (num 14)) := by
  have e := (GaussianRationalPowerAlgebra.qmul_commutative (reciprocal u) u).eqTrans
    (reciprocal_identity_of_lower u one D (le_refl one) hD hu)
  exact distance_congr e.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (distance_radius_mono_same (unit_positive _) (zero_le (num 7))
      (GaussianRationalPowerDifference.distance_refl_zero qone _ (unit_positive _)))

/-- Both principal factors and the retained factor use the same factorial
cutoff and real abscissa. The original chart sample is taken at its actual
name clock. All accuracy and size conditions are explicit integer bounds. -/
theorem center_lower_with (compact : Bool) (M t p p₀ p₂ K q o J J' S H j R : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hH' : Γ ⊢[PRAAx] le (two*H) (J'+num 8))
    (hR : Γ ⊢[PRAAx] le one R)
    (hj₀ : Γ ⊢[PRAAx] le S (R*PrincipalPoleOrdinateFloor.height (two*j) (S*(two*H)))) :
    let E := shift compact q J J' H R
    let T := S*E
    let U := target q M K p₀ (T+S) T zero zero T
    let V := correction p M q o S H j E
    let W := target q M K p₂ (T+S) T ((two*j)*E) (T*(two*H)) T
    (Γ ⊢[PRAAx] le (minimum E) M) →
    (Γ ⊢[PRAAx] le (stage (tailIndex (num 14) zero T) zero T) M) →
    (Γ ⊢[PRAAx] le (observationFloor M q o S H j E) t) → (Γ ⊢[PRAAx] le t p) →
    (Γ ⊢[PRAAx] le (PrincipalFactorialEulerProduct.phaseFloor M E) p₀) →
    (Γ ⊢[PRAAx] le (PrincipalNonzeroCorrectionLower.phaseFloor M q J' (two*H) S (two*j) E) p₂) →
    (Γ ⊢[PRAAx] le (clocks (modulus q M) (PrincipalFactorialEulerProduct.length M E) p₀ (T+S) T zero zero T) K) →
    (Γ ⊢[PRAAx] le (PrincipalNonzeroCorrectionLower.weightFloor M q J' (two*H) S (two*j) E p₂) K) →
    (Γ ⊢[PRAAx] bounded (eulerCombination U V W) (num 3) two) →
    (Γ ⊢[PRAAx] lower (center t q o J S H j) (lipschitz q J) E) := by
  intro E T U V W hM hA ht hp h₀ h₂ hK₀ hK₂ hJoint
  let D := factorCap compact q J' H R
  let F := shifted t q o S H j E
  have hE : Γ ⊢[PRAAx] le one E := shift_positive compact q J J' H R
  have hT := positive_product _ _ hS hE
  have hi : Γ ⊢[PRAAx] lt T (T+S) := le_congr (by ipra_ring) (.eqRefl _) (add_le_add_left T hS)
  have late : Γ ⊢[PRAAx] le (two*E) (unit t) := le_trans (binary_length_correct (two*E)).andE₁
    (GaussianExponentialReference.unit_monotone (le_trans (le_add_right _ _) ht))
  have fUnit := CofinalFactorialEulerProduct.strict_product_near_one (num 14) M t p q o (T+S) T (j*E) (T*H) T
    (.andI hq (.andI ho (.andI hT (.andI hi hT)))) hA (le_trans (le_add_left _ _) ht) hp
  have change := RetainedNearOneVertex.shifted_to_center t q o J S H j E hq ho hS hE hj hH late
  have j₂ : Γ ⊢[PRAAx] le (two*j) (two*(S*(two*H))) :=
    le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left two hj)
  have uLower := PrincipalNonzeroCorrectionLower.zero_ordinate_lower M q S E p₀ K hq hS hE hM h₀ hK₀
  have wLower : Γ ⊢[PRAAx] lower W one D := by
    cases compact
    · exact PrincipalNonzeroCorrectionLower.correction_lower M q J' (two*H) S (two*j) E p₂ K R hq hS hE j₂ hH' hR hj₀ hM h₂ hK₂
    · exact PrincipalNonzeroCorrectionLower.compact_lower M q J' (two*H) S (two*j) E p₂ K R hq hS hE j₂ hH' hR hj₀ hM h₂ hK₂
  have hC := positive_product _ _ (Common.one_le_succ (num 23)) hE
  have hD : Γ ⊢[PRAAx] le one D := by
    cases compact <;> exact positive_product _ _ Common.one_le_two
      (positive_product _ _ (le_trans Common.one_le_two (le_add_right two _)) hR)
  have unit := NonrealEulerProductTransport.product_near_one_dyadic (reciprocal U) F (reciprocal W)
    U V W (num 14) (le_refl _) (inverse_unit U (num 24*E) hC uLower) fUnit (inverse_unit W D hD wLower)
  have fCan : Γ ⊢[PRAAx] canonical F := canonical_congr
    (RawCharacterFractionalLogName.sample_at t q o (T+S) T (j*E) (T*H) T zero) (GaussianRationalFiniteSum.sum_canonical _ _ _)
  have cCan : Γ ⊢[PRAAx] canonical (center t q o J S H j) := canonical_congr
    (RetainedTaylorEvaluationName.sample_at t q o J _) (GaussianRationalHorner.horner_canonical _ _ _)
  exact NonrealEulerApproximateCenterPayment.center_lower_with_slack (reciprocal U) F (reciprocal W) _ E
    (num 12) (lipschitz q J) D two hE (Common.one_le_succ (num 11)) Common.one_le_two cCan fCan
    (bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
      (inverse_bound U one (num 24*E) (le_refl one) hC uLower))
    (inverse_bound W one D (le_refl one) hD wLower) change
    (NonrealEulerApproximateCenterPayment.approximate_inverse_lower _ _ hJoint unit) (payment compact q J J' H R)

theorem center_lower (M t p p₀ p₂ K q o J J' S H j R : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hH' : Γ ⊢[PRAAx] le (two*H) (J'+num 8))
    (hR : Γ ⊢[PRAAx] le one R)
    (hj₀ : Γ ⊢[PRAAx] le S (R*PrincipalPoleOrdinateFloor.height (two*j) (S*(two*H)))) :
    let E := stepDen q J J' H R
    let T := S*E
    let U := target q M K p₀ (T+S) T zero zero T
    let V := correction p M q o S H j E
    let W := target q M K p₂ (T+S) T ((two*j)*E) (T*(two*H)) T
    (Γ ⊢[PRAAx] le (minimum E) M) →
    (Γ ⊢[PRAAx] le (stage (tailIndex (num 14) zero T) zero T) M) →
    (Γ ⊢[PRAAx] le (observationFloor M q o S H j E) t) → (Γ ⊢[PRAAx] le t p) →
    (Γ ⊢[PRAAx] le (PrincipalFactorialEulerProduct.phaseFloor M E) p₀) →
    (Γ ⊢[PRAAx] le (PrincipalNonzeroCorrectionLower.phaseFloor M q J' (two*H) S (two*j) E) p₂) →
    (Γ ⊢[PRAAx] le (clocks (modulus q M) (PrincipalFactorialEulerProduct.length M E) p₀ (T+S) T zero zero T) K) →
    (Γ ⊢[PRAAx] le (PrincipalNonzeroCorrectionLower.weightFloor M q J' (two*H) S (two*j) E p₂) K) →
    (Γ ⊢[PRAAx] bounded (eulerCombination U V W) (num 3) two) →
    (Γ ⊢[PRAAx] lower (center t q o J S H j) (lipschitz q J) E) :=
  center_lower_with false M t p p₀ p₂ K q o J J' S H j R hq ho hS hj hH hH' hR hj₀

def cutoffFor (S E : PTm n) :=
  maximum (minimum E) (stage (tailIndex (num 14) zero (S*E)) zero (S*E))

def factorialCutoff (q J J' H S R : PTm n) := cutoffFor S (stepDen q J J' H R)

def axisPhase (g M E : PTm n) := g+PrincipalFactorialEulerProduct.phaseFloor M E

def squarePhase (g M q J' H S j E : PTm n) :=
  g+PrincipalNonzeroCorrectionLower.phaseFloor M q J' (two*H) S (two*j) E

def tableClock (g M q o J' S H j E : PTm n) :=
  let T := S*E
  let p₀ := axisPhase g M E
  let p₂ := squarePhase g M q J' H S j E
  let a := clocks (modulus q M) (PrincipalFactorialEulerProduct.length M E) p₀ (T+S) T zero zero T
  let b := PrincipalNonzeroCorrectionLower.weightFloor M q J' (two*H) S (two*j) E p₂
  (g+observationFloor M q o S H j E)+(a+b)

/-- The clocks can be computed before inspecting the joint product bound.
The free parameter g can pay a separate per-factor accuracy target and
raises the phase clocks of both principal tables. -/
theorem scheduled_with (compact : Bool) (g q o J J' S H j R : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hH' : Γ ⊢[PRAAx] le (two*H) (J'+num 8))
    (hR : Γ ⊢[PRAAx] le one R)
    (hj₀ : Γ ⊢[PRAAx] le S (R*PrincipalPoleOrdinateFloor.height (two*j) (S*(two*H)))) :
    let E := shift compact q J J' H R
    let T := S*E
    let M := cutoffFor S E
    let t := g+observationFloor M q o S H j E
    let p := tableClock g M q o J' S H j E
    let K := commonWeightClock p T
    let U := target q M K (axisPhase g M E) (T+S) T zero zero T
    let V := correction p M q o S H j E
    let W := target q M K (squarePhase g M q J' H S j E) (T+S) T ((two*j)*E) (T*(two*H)) T
    (Γ ⊢[PRAAx] bounded (eulerCombination U V W) (num 3) two) →
    (Γ ⊢[PRAAx] lower (center t q o J S H j) (lipschitz q J) E) := by
  intro E T M t p K U V W h
  let u := axisPhase g M E
  let v := squarePhase g M q J' H S j E
  let a := clocks (modulus q M) (PrincipalFactorialEulerProduct.length M E) u (T+S) T zero zero T
  let b := PrincipalNonzeroCorrectionLower.weightFloor M q J' (two*H) S (two*j) E v
  have hE : Γ ⊢[PRAAx] le one E := shift_positive compact q J J' H R
  have hT := positive_product _ _ hS hE
  let e := GaussianFastValueCut.exponent ChangedLevelEulerFactorName.cost p
  have he : Γ ⊢[PRAAx] le p e := le_add_right _ _
  have mul : Γ ⊢[PRAAx] le e (e*T) := le_congr (Common.mul_one_right e) (.eqRefl _) (mul_le_mul_left e hT)
  have hK : Γ ⊢[PRAAx] le p K := le_trans he (le_trans mul (le_trans (le_succ_self _) (le_add_right _ _)))
  have stagePaid : Γ ⊢[PRAAx] le (observationFloor M q o S H j E) t := le_add_left _ _
  have later : Γ ⊢[PRAAx] le t p := le_add_right _ _
  have clocksTogether := le_trans (le_add_left (a+b) t) hK
  exact center_lower_with compact M t p u v K q o J J' S H j R hq ho hS hj hH hH' hR hj₀
    (maximum_left _ _) (maximum_right _ _) stagePaid later
    (le_add_left _ _) (le_add_left _ _) (le_trans (le_add_right a b) clocksTogether)
    (le_trans (le_add_left b a) clocksTogether) h

theorem scheduled (g q o J J' S H j R : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hH' : Γ ⊢[PRAAx] le (two*H) (J'+num 8))
    (hR : Γ ⊢[PRAAx] le one R)
    (hj₀ : Γ ⊢[PRAAx] le S (R*PrincipalPoleOrdinateFloor.height (two*j) (S*(two*H)))) :
    let E := stepDen q J J' H R
    let T := S*E
    let M := factorialCutoff q J J' H S R
    let t := g+observationFloor M q o S H j E
    let p := tableClock g M q o J' S H j E
    let K := commonWeightClock p T
    let U := target q M K (axisPhase g M E) (T+S) T zero zero T
    let V := correction p M q o S H j E
    let W := target q M K (squarePhase g M q J' H S j E) (T+S) T ((two*j)*E) (T*(two*H)) T
    (Γ ⊢[PRAAx] bounded (eulerCombination U V W) (num 3) two) →
    (Γ ⊢[PRAAx] lower (center t q o J S H j) (lipschitz q J) E) :=
  scheduled_with false g q o J J' S H j R hq ho hS hj hH hH' hR hj₀

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalSquareCenter
