import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedNearOneVertex
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.CofinalFactorialEulerProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.NonrealEulerProductTransport
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.NonrealEulerDirectShift
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.PrincipalRawPrefixUpper

/-! The finite Euler center payment on actual report vertices. The two
retained inverse-product errors and both analytic chart bounds are paid
internally at a common factorial level and shared observation clocks. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedEulerCenterReadback

open_ipra
open LeanProofs.IPRA.Analysis
open GeneratedExponentTables (count)
open GaussianCoefficientNameBounds (unit)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianRationalHorner (canonical canonical_congr qmul positive_product)
open GaussianRationalReciprocal (qone bound_congr)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalLowerBounds (lower)
open QuadraticRightBoxGrid (centeredVertex)
open FactorialLevelEulerProduct (modulus)
open CofinalFactorialEulerProduct (commonFloor height)
open NonrealEulerCenterPayment (eulerCombination)
open NonrealEulerApproximateCenterPayment (shiftDenominator)
open RawCharacterFractionalLogName (nameF data tailIndex)
open RawCharacterFractionalLogTail (stage)
open PrincipalTaylorCommonRowError (rawHead)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def lipschitz (q J : PTm n) := one+RetainedTaylorValueLipschitz.cap q J
def squareCap (q J : PTm n) := two+RetainedTaylorUniformValueBound.cap q J
def stepDen (q J J' : PTm n) := shiftDenominator (num 6) (lipschitz q J) (squareCap q J')

/-- The direct choice takes the least integer strictly above the
fourth-power Euler payment. -/
def stepDenFor (direct : Bool) (q J J' : PTm n) :=
  if direct then NonrealEulerDirectShift.denominator (num 6) (lipschitz q J) (squareCap q J')
  else stepDen q J J'

theorem step_positive (direct : Bool) (q J J' : PTm n) :
    Γ ⊢[PRAAx] le one (stepDenFor direct q J J') := by
  cases direct
  · exact pw_one_le (Common.one_le_succ _) _
  · exact Common.one_le_succ _


def center (s q o J S H j : PTm n) :=
  ap2 RetainedTaylorEvaluationName.nameF s (RetainedTaylorEvaluationName.data q o J (centeredVertex J S H S j))

def shifted (t q o S H j E : PTm n) :=
  let T := S*E
  ap2 nameF t (data q o (T+S) T (j*E) (T*H) T zero)

def correction (p A q o S H j E : PTm n) :=
  let T := S*E
  let m := quo (modulus q A) q
  GaussianEulerCorrection.correction (q*m) (ChangedLevelNamedFactorTable.table p q m o (T+S) T (j*E) (T*H) T)

def branchFloor (s A q o S H j E : PTm n) :=
  let T := S*E
  commonFloor s A q o (T+S) T (j*E) (T*H) T (height (j*E) (T*H)) one

def observationFloor (s A q o o' S H j E : PTm n) :=
  binaryLength (two*E)+(branchFloor s A q o S H j E+branchFloor s A q o' S (two*H) (two*j) E)

private theorem branch_unit (r A t p q o S H j E : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hE : Γ ⊢[PRAAx] le one E)
    (hA : Γ ⊢[PRAAx] le (stage (tailIndex r zero (S*E)) zero (S*E)) A)
    (ht : Γ ⊢[PRAAx] le (branchFloor r A q o S H j E) t) (hp : Γ ⊢[PRAAx] le t p) :
    Γ ⊢[PRAAx] distanceBounded (qmul (shifted t q o S H j E) (correction p A q o S H j E))
      qone (num 7) (unit r) := by
  let T := S*E
  have hT := positive_product _ _ hS hE
  have hi : Γ ⊢[PRAAx] lt T (T+S) := le_congr (by ipra_ring) (.eqRefl _) (add_le_add_left T hS)
  exact CofinalFactorialEulerProduct.strict_product_near_one r A t p q o (T+S) T (j*E) (T*H) T
    (.andI hq (.andI ho (.andI hT (.andI hi hT)))) hA ht hp

/-- Accept a principal prefix at the same rational abscissa, including
an unreduced fraction used verbatim by the two named character samplers. -/
theorem center_lower_of_principal_with (direct : Bool) (r A t p q o o' J J' S H j P u₀ : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (ho' : Γ ⊢[PRAAx] lt o' (count q)) (hS : Γ ⊢[PRAAx] le one S)
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hH' : Γ ⊢[PRAAx] le (two*H) (J'+num 8)) (hr : Γ ⊢[PRAAx] le (num 14) r) :
    let E := stepDenFor direct q J J'
    (Γ ⊢[PRAAx] le (stage (tailIndex r zero (S*E)) zero (S*E)) A) →
    (Γ ⊢[PRAAx] le (observationFloor r A q o o' S H j E) t) → (Γ ⊢[PRAAx] le t p) →
    (Γ ⊢[PRAAx] bounded P (num 12*E) one) →
    (Γ ⊢[PRAAx] distanceBounded (qmul P u₀) qone (num 7) (unit r)) →
    (Γ ⊢[PRAAx] bounded (eulerCombination u₀ (correction p A q o S H j E)
      (correction p A q o' S (two*H) (two*j) E)) (num 3) two) →
    (Γ ⊢[PRAAx] lower (center t q o J S H j) (lipschitz q J) E) := by
  intro E hA ht hp pCap hPrincipal hInverse
  let T := S*E
  let F := shifted t q o S H j E
  let G := shifted t q o' S (two*H) (two*j) E
  let C := correction p A q o S H j E
  let B := correction p A q o' S (two*H) (two*j) E
  have hE : Γ ⊢[PRAAx] le one E := step_positive direct q J J'
  have hT := positive_product _ _ hS hE
  have hST : Γ ⊢[PRAAx] le S T := le_congr (Common.mul_one_right S) (.eqRefl _) (mul_le_mul_left S hE)
  let b1 := branchFloor r A q o S H j E
  let b2 := branchFloor r A q o' S (two*H) (two*j) E
  have starts : Γ ⊢[PRAAx] le (b1+b2) t := le_trans (le_add_left _ _) ht
  have late : Γ ⊢[PRAAx] le (two*E) (unit t) := le_trans (binary_length_correct (two*E)).andE₁
    (GaussianExponentialReference.unit_monotone (le_trans (le_add_right _ _) ht))
  have fUnit := branch_unit r A t p q o S H j E hq ho hS hE hA (le_trans (le_add_right b1 b2) starts) hp
  have gUnit := branch_unit r A t p q o' S (two*H) (two*j) E hq ho' hS hE hA (le_trans (le_add_left b2 b1) starts) hp
  have joint := NonrealEulerProductTransport.product_near_one_dyadic P F G u₀ C B r hr hPrincipal fUnit gUnit
  have hi : Γ ⊢[PRAAx] lt T (T+S) := le_congr (by ipra_ring) (.eqRefl _) (add_le_add_left T hS)
  have hi4 : Γ ⊢[PRAAx] le (T+S) (num 4*T) := by ipra_le sl hST + 2*sl (zero_le T)
  have j' : Γ ⊢[PRAAx] le ((two*j)*E) (two*(T*(two*H))) := le_congr (by ipra_ring)
    (by dsimp only [T]; ipra_ring) (mul_le_mul_left (two*E) hj)
  have square := RetainedNearOneVertex.fractional_bound t q o' J' T (two*H) (T+S) ((two*j)*E) hq ho' hT hi hi4 j' hH'
  have change := RetainedNearOneVertex.shifted_to_center t q o J S H j E hq ho hS hE hj hH late
  have fCan : Γ ⊢[PRAAx] canonical F := canonical_congr
    (RawCharacterFractionalLogName.sample_at t q o (T+S) T (j*E) (T*H) T zero) (GaussianRationalFiniteSum.sum_canonical _ _ _)
  have cCan : Γ ⊢[PRAAx] canonical (center t q o J S H j) := canonical_congr
    (RetainedTaylorEvaluationName.sample_at t q o J _) (GaussianRationalHorner.horner_canonical _ _ _)
  have principal : Γ ⊢[PRAAx] bounded P (two*(num 6*E)) one :=
    bound_congr (.eqRefl P) (by ipra_ring) (.eqRefl _) pCap
  cases direct
  · exact NonrealEulerApproximateCenterPayment.approximate_euler_center_lower P F G _ _ (num 6)
      (lipschitz q J) (squareCap q J') (Common.one_le_succ (num 5)) cCan fCan principal square change hInverse joint
  · exact NonrealEulerDirectShift.center_lower P F G _ _ (num 6) (lipschitz q J) (squareCap q J')
      (Common.one_le_succ (num 5)) cCan fCan principal square change hInverse joint

theorem center_lower_of_principal (r A t p q o o' J J' S H j P u₀ : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (ho' : Γ ⊢[PRAAx] lt o' (count q)) (hS : Γ ⊢[PRAAx] le one S)
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hH' : Γ ⊢[PRAAx] le (two*H) (J'+num 8)) (hr : Γ ⊢[PRAAx] le (num 14) r) :
    let E := stepDen q J J'
    (Γ ⊢[PRAAx] le (stage (tailIndex r zero (S*E)) zero (S*E)) A) →
    (Γ ⊢[PRAAx] le (observationFloor r A q o o' S H j E) t) → (Γ ⊢[PRAAx] le t p) →
    (Γ ⊢[PRAAx] bounded P (num 12*E) one) →
    (Γ ⊢[PRAAx] distanceBounded (qmul P u₀) qone (num 7) (unit r)) →
    (Γ ⊢[PRAAx] bounded (eulerCombination u₀ (correction p A q o S H j E)
      (correction p A q o' S (two*H) (two*j) E)) (num 3) two) →
    (Γ ⊢[PRAAx] lower (center t q o J S H j) (lipschitz q J) E) :=
  center_lower_of_principal_with false r A t p q o o' J J' S H j P u₀ hq ho ho' hS hj hH hH' hr

/-- Use the actual principal unit-row prefix at the same abscissa and
zero ordinate. The two remaining Euler conditions concern its inverse
and the bound for the joint inverse product on the common prime table. -/
theorem center_lower (r A t p q o o' J J' S H j X K h u₀ : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (ho' : Γ ⊢[PRAAx] lt o' (count q)) (hS : Γ ⊢[PRAAx] le one S)
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hH' : Γ ⊢[PRAAx] le (two*H) (J'+num 8)) (hr : Γ ⊢[PRAAx] le (num 14) r)
    (hphase : Γ ⊢[PRAAx] le (num 7) h) :
    let E := stepDen q J J'
    (Γ ⊢[PRAAx] le (stage (tailIndex r zero (S*E)) zero (S*E)) A) →
    (Γ ⊢[PRAAx] le (observationFloor r A q o o' S H j E) t) → (Γ ⊢[PRAAx] le t p) →
    (Γ ⊢[PRAAx] distanceBounded (qmul (rawHead X q K h (E+one) E zero zero one) u₀) qone (num 7) (unit r)) →
    (Γ ⊢[PRAAx] bounded (eulerCombination u₀ (correction p A q o S H j E)
      (correction p A q o' S (two*H) (two*j) E)) (num 3) two) →
    (Γ ⊢[PRAAx] lower (center t q o J S H j) (lipschitz q J) E) := by
  intro E hA ht hp hPrincipal hInverse
  have hE : Γ ⊢[PRAAx] le one E := pw_one_le (Common.one_le_succ _) _
  exact center_lower_of_principal r A t p q o o' J J' S H j _ u₀ hq ho ho' hS hj hH hH' hr hA ht hp
    (PrincipalRawPrefixUpper.varying q X K h E zero zero one hq hphase hE (le_refl one)) hPrincipal hInverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedEulerCenterReadback
