import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.NonrealEulerTwistedCorrection
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.RetainedEulerCenterReadback

/-! At every report ordinate, a nonreal retained character has an
explicit nonzero margin on the original centered Taylor sample at
Re(s)=1. The two character factors use the original report's (possibly
unreduced) rational abscissa, and all three corrections share one mask. -/

set_option autoImplicit false
set_option maxHeartbeats 880000
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedNonrealOrdinateCenter

open_ipra
open LeanProofs.IPRA.Analysis
open Products (fact)
open GeneratedExponentTables (count)
open GeneratedCharacterSquare (squareIndex squareSourceDigit square_index_lookup)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalReciprocal (qone bound_congr)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalLowerBounds (lower)
open GaussianRationalDistanceOrder (distance_radius_mono_same)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono_one)
open GaussianDyadicPrefixBounds (capLinear)
open GaussianEulerCorrection (correction)
open NonrealEulerCenterPayment (eulerCombination)
open FactorialLevelEulerProduct (modulus)
open RetainedEulerCenterReadback (center lipschitz stepDen stepDenFor step_positive observationFloor center_lower_of_principal_with)
open PrincipalPrimeFactorTable (clocks table)
open PrincipalFactorialEulerProduct (target)
open PrincipalTaylorCommonRowError (rawHead)
open NonrealEulerCorrectionCap (commonWeightClock combination_congr)
open NonrealEulerTwistedCorrection (rowStage)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cutoff (S E : PTm n) :=
  PrincipalFactorialEulerAccuracy.minimum (num 14) E+RawCharacterFractionalLogTail.stage
    (RawCharacterFractionalLogName.tailIndex (num 14) zero (S*E)) zero (S*E)

def centerClock (q o J J' S H j : PTm n) :=
  let E := stepDen q J J'
  observationFloor (num 14) (cutoff S E) q o (squareIndex q o) S H j E

def centerClockFor (direct : Bool) (q o J J' S H j : PTm n) :=
  let E := stepDenFor direct q J J'
  observationFloor (num 14) (cutoff S E) q o (squareIndex q o) S H j E

private theorem correction_read (p M q o S H j E u v : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hu : Γ ⊢[PRAAx] j*E ≐ u) (hv : Γ ⊢[PRAAx] (S*E)*H ≐ v) :
    let T := S*E
    Γ ⊢[PRAAx] RetainedEulerCenterReadback.correction p M q o S H j E ≐
      correction (modulus q M) (ChangedLevelNamedFactorTable.table p q (fact M) o (T+S) T u v T) := by
  intro T
  let m := quo (modulus q M) q
  have e : Γ ⊢[PRAAx] m ≐ fact M := Division.quo_eq_mul (Common.pos_of_one_le hq) (.eqRefl _)
  change Γ ⊢[PRAAx] correction (q*m) (ChangedLevelNamedFactorTable.table p q m o (T+S) T (j*E) ((S*E)*H) T) ≐
    correction (q*fact M) (ChangedLevelNamedFactorTable.table p q (fact M) o (T+S) T u v T)
  ipra_congr (correction (var 0) (ChangedLevelNamedFactorTable.table (var 1) (var 2) (var 3) (var 4) (var 5)
    (var 6) (var 7) (var 8) (var 6)) : PTm 9)
    with [congrMul (.eqRefl q) e,.eqRefl p,.eqRefl q,e,.eqRefl o,.eqRefl (T+S),.eqRefl T,hu,hv]
    using [GaussianEulerCorrection.subst_correction,ChangedLevelNamedFactorTable.subst_table]

/-- An unconditional margin on every sufficiently late original
Taylor sample at the center abscissa and any supported report ordinate. -/
theorem center_lower_with (direct : Bool) (t q o j₀ J J' S H j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hj₀ : Γ ⊢[PRAAx] lt j₀ q) (hnr : Γ ⊢[PRAAx] lt one (squareSourceDigit q o j₀))
    (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hH' : Γ ⊢[PRAAx] le (two*H) (J'+num 8))
    (ht : Γ ⊢[PRAAx] le (centerClockFor direct q o J J' S H j) t) :
    Γ ⊢[PRAAx] lower (center t q o J S H j) (lipschitz q J) (stepDenFor direct q J J') := by
  let E := stepDenFor direct q J J'
  let T := S*E
  let r := (num 14 : PTm n)
  let M := cutoff S E
  let m := fact M
  let Q := modulus q M
  let s := rowStage q m
  let u := j*E
  let v := T*H
  let h := PrincipalFactorialEulerAccuracy.phase r M E
  let X := PrincipalFactorialEulerAccuracy.length r M E
  let c := clocks Q X h (T+S) T zero zero T
  let p := (t+(s+s+num 18))+c
  let K := commonWeightClock p T
  let W := target q M K h (T+S) T zero zero T
  let P := rawHead X q K h (T+S) T zero zero T
  have hE : Γ ⊢[PRAAx] le one E := step_positive direct q J J'
  have hT := positive_product _ _ hS hE
  have hq' := Common.pos_of_one_le hq
  have ho' := (square_index_lookup q o j₀ hq' ho hj₀ hnr).andE₁
  have hp : Γ ⊢[PRAAx] le t p := le_trans (le_add_right _ _) (le_add_right _ _)
  have sPay : Γ ⊢[PRAAx] le (s+s+num 18) p := le_trans (le_add_left _ _) (le_add_right _ _)
  have hc : Γ ⊢[PRAAx] le c K := le_trans (le_add_left _ _) (PrincipalFactorialNamedClock.common_clock_later p T hT)
  have hg : Γ ⊢[PRAAx] RawCharacterDyadicRate.gap E (T+S) T :=
    .andI (le_add_right _ _) (le_of_eq_add (d := zero) (by dsimp only [T]; ipra_ring))
  have h₇ : Γ ⊢[PRAAx] le (num 7) h := le_add_left _ _
  have pCap : Γ ⊢[PRAAx] bounded P (num 12*E) one := by
    apply bounded_radius_mono_one _ (PrincipalRawPrefixUpper.head q X K h (T+S) T zero zero T E hq h₇ hT hT hE hg)
    unfold capLinear
    ipra_le 4*sl hE
  have near := PrincipalFactorialEulerAccuracy.product_near r q M K h (T+S) T zero zero T E
    hq hT hT hE hg (le_add_right _ _) (le_refl _) hc
  have e₀ : Γ ⊢[PRAAx] distanceBounded (qmul P W) qone (num 7) (unit r) :=
    distance_radius_mono_same (unit_positive r) (le_of_eq_add (d := num 5) (by ipra_ring)) near
  have left := correction_read p M q o S H j E u v hq (.eqRefl _) (.eqRefl _)
  have right := correction_read p M q (squareIndex q o) S (two*H) (two*j) E (two*u) (two*v) hq
    (by dsimp only [u]; ipra_ring) (by dsimp only [v,T]; ipra_ring)
  have joint := NonrealEulerTwistedCorrection.correction_cap false p q m o j₀ h (s+num 3) (T+S) T u v T T
    hq' ho (.andI hj₀ hnr) hT hT sPay (le_refl _)
  exact center_lower_of_principal_with direct r M t p q o (squareIndex q o) J J' S H j P W hq ho ho' hS hj hH hH'
    (le_refl _) (le_add_left _ _) ht hp pCap e₀
    (bound_congr (combination_congr (.eqRefl W) left.eqSymm right.eqSymm) (.eqRefl _) (.eqRefl _) joint)

theorem center_lower (t q o j₀ J J' S H j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hj₀ : Γ ⊢[PRAAx] lt j₀ q) (hnr : Γ ⊢[PRAAx] lt one (squareSourceDigit q o j₀))
    (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hH' : Γ ⊢[PRAAx] le (two*H) (J'+num 8))
    (ht : Γ ⊢[PRAAx] le (centerClock q o J J' S H j) t) :
    Γ ⊢[PRAAx] lower (center t q o J S H j) (lipschitz q J) (stepDen q J J') :=
  center_lower_with false t q o j₀ J J' S H j hq ho hj₀ hnr hS hj hH hH' ht

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedNonrealOrdinateCenter
