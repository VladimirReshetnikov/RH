import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.PrincipalFactorialEulerProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalNonzeroOrdinateUpper

/-! The actual factorial-level principal Euler correction stays bounded
away from zero on each nonzero original grid ordinate as the real part
approaches one. All cutoff and precision floors are chosen in order. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalNonzeroCorrectionLower

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalLowerBounds (lower)
open GaussianBoundedInverseApartness (lower_near_one factor_lower)
open GaussianRationalHorner (positive_product)
open GaussianCoefficientNameBounds (unit_positive)
open GaussianDyadicRowTail (cutoff)
open PrincipalTaylorCommonRowError (rawHead)
open GaussianRootSchedule (binaryLength)
open PrincipalFactorialEulerProduct (target stage minimum shortStage chainStage)
open FactorialLevelEulerProduct (modulus)
open PrincipalPrimeFactorTable (clocks)
open PrincipalTaylorRawTerminalAgreement (outerCutoff phaseClock weightClock)
open PrincipalNonzeroOrdinateUpper (correctedCap ambient box)
open PrincipalPoleOrdinateFloor (height)
open LeanProofs.IPRA.Foundations.DemandClosure (maximum maximum_left maximum_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cap (q J H R : PTm n) := (two+correctedCap q J H)*R

/-- On the same refined abscissa as the other factors, the zero-height
principal correction loses only the simple-pole factor E. The predicate
on K uses the internal principal phase clock, which can be chosen first. -/
theorem zero_ordinate_lower (M q S E p K : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hS : Γ ⊢[PRAAx] le one S) (hE : Γ ⊢[PRAAx] le one E)
    (hM : Γ ⊢[PRAAx] le (minimum E) M)
    (hp : Γ ⊢[PRAAx] le (PrincipalFactorialEulerProduct.phaseFloor M E) p) :
    let T := S*E
    let N := PrincipalFactorialEulerProduct.length M E
    (Γ ⊢[PRAAx] le (clocks (modulus q M) N p (T+S) T zero zero T) K) →
    (Γ ⊢[PRAAx] lower (target q M K p (T+S) T zero zero T) one (num 24*E)) := by
  intro T N hK
  let t := stage M E
  have hT := positive_product _ _ hS hE
  have h7 := le_trans (le_add_left (num 7) _) hp
  have gap : Γ ⊢[PRAAx] RawCharacterDyadicRate.gap E (T+S) T :=
    .andI (le_add_right T S) (le_of_eq_add (d := zero) (by dsimp only [T]; ipra_ring))
  have near := PrincipalFactorialEulerProduct.near_unit q M N K p (T+S) T zero zero T E t
    hq hT hT h7 hE gap hM (le_add_right _ _) (le_add_left _ _) (le_refl N)
    (le_trans (le_add_right _ _) hp) hK
  have raw := PrincipalRawPrefixUpper.head q N K p (T+S) T zero zero T E hq h7 hT hT hE gap
  have small : Γ ⊢[PRAAx] le (two*GaussianDyadicPrefixBounds.capLinear two E) (num 12*E) := by
    unfold GaussianDyadicPrefixBounds.capLinear
    ipra_le 4*sl hE
  have hC := positive_product _ _ (Common.one_le_succ (num 11)) hE
  exact GaussianRationalLowerBounds.lower_congr (.eqRefl _) (.eqRefl _) (by ipra_ring)
    (factor_lower _ _ one two (num 12*E) Common.one_le_two hC (lower_near_one _ near)
       (GaussianCoefficientNameBounds.bounded_radius_mono_one small raw))

/-- The common prefix length pays the regularized Taylor comparison
and the principal prime-stripping recursion. -/
def length (M q J H E : PTm n) := maximum (outerCutoff q J zero (ambient H)) (cutoff E (stage M E))

def phaseFloor (M q J H S j E : PTm n) :=
  let N := length M q J H E
  let T := S*E
  phaseClock N q J zero (ambient H) (box H) (T+S) T (j*E) (T*H) T +
    (stage M E+binaryLength (N*num 316)+num 7)

def weightFloor (M q J H S j E p : PTm n) :=
  let N := length M q J H E
  let T := S*E
  weightClock q J zero (ambient H) p T + clocks (modulus q M) N p (T+S) T (j*E) (T*H) T

private theorem correction_from_head (M q J H S j E p K C : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S) (hE : Γ ⊢[PRAAx] le one E)
    (hC : Γ ⊢[PRAAx] le one C) (hM : Γ ⊢[PRAAx] le (minimum E) M)
    (hp : Γ ⊢[PRAAx] le (phaseFloor M q J H S j E) p)
    (hK : Γ ⊢[PRAAx] le (weightFloor M q J H S j E p) K) :
    let T := S*E
    let N := length M q J H E
    ((Γ ⊢[PRAAx] le one N) → (Γ ⊢[PRAAx] le (num 7) p) →
      (Γ ⊢[PRAAx] le (outerCutoff q J zero (ambient H)) N) →
      (Γ ⊢[PRAAx] le (phaseClock N q J zero (ambient H) (box H) (T+S) T (j*E) (T*H) T) p) →
      (Γ ⊢[PRAAx] le (weightClock q J zero (ambient H) p T) K) →
      (Γ ⊢[PRAAx] GaussianRationalMetric.bounded (rawHead N q K p (T+S) T (j*E) (T*H) T) C one)) →
    (Γ ⊢[PRAAx] lower (target q M K p (T+S) T (j*E) (T*H) T) one (two*C)) := by
  intro T N bound
  let t := stage M E
  let F := phaseClock N q J zero (ambient H) (box H) (T+S) T (j*E) (T*H) T
  let V := t+binaryLength (N*num 316)
  have hT := positive_product _ _ hS hE
  have ln : Γ ⊢[PRAAx] le (cutoff E t) N := maximum_right _ _
  have hn := le_trans (unit_positive (t*E)) ln
  have hF : Γ ⊢[PRAAx] le F p := le_trans (le_add_right F _) hp
  have hV := le_trans (le_add_left (V+num 7) F) hp
  have h7 : Γ ⊢[PRAAx] le (num 7) p := le_trans (le_add_left (num 7) V) hV
  have gap : Γ ⊢[PRAAx] RawCharacterDyadicRate.gap E (T+S) T :=
    .andI (le_add_right T S) (le_of_eq_add (d := zero) (by dsimp only [T]; ipra_ring))
  have near := PrincipalFactorialEulerProduct.near_unit q M N K p (T+S) T (j*E) (T*H) T E t
    hq hT hT h7 hE gap hM (le_add_right _ _) (le_add_left _ _) ln
    (le_trans (le_add_right V (num 7)) hV) (le_trans (le_add_left _ _) hK)
  have up := bound hn h7 (maximum_left _ _) hF (le_trans (le_add_right _ _) hK)
  exact factor_lower _ _ one two C Common.one_le_two hC (lower_near_one _ near) up

/-- A lower bound independent of the abscissa denominator and of every
Euler clock, including the factorial cutoff. -/
theorem correction_lower (M q J H S j E p K R : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S) (hE : Γ ⊢[PRAAx] le one E)
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hR : Γ ⊢[PRAAx] le one R) (hz : Γ ⊢[PRAAx] le S (R*height j (S*H)))
    (hM : Γ ⊢[PRAAx] le (minimum E) M)
    (hp : Γ ⊢[PRAAx] le (phaseFloor M q J H S j E) p)
    (hK : Γ ⊢[PRAAx] le (weightFloor M q J H S j E p) K) :
    let T := S*E
    Γ ⊢[PRAAx] lower (target q M K p (T+S) T (j*E) (T*H) T) one (two*cap q J H R) := by
  apply correction_from_head M q J H S j E p K _ hq hS hE
    (positive_product _ _ (le_trans Common.one_le_two (le_add_right two _)) hR) hM hp hK
  exact PrincipalNonzeroOrdinateUpper.shifted_head _ q J H S j E K p R hq hS hE hj hH hR hz

def compactCap (q J H R : PTm n) := (two+PrincipalNonzeroOrdinateUpper.compactCap q J H)*R

/-- The correction at a nonzero ordinate has a lower denominator expressed
entirely in the modulus, chart, height bound, and inverse ordinate bound. -/
theorem compact_lower (M q J H S j E p K R : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S) (hE : Γ ⊢[PRAAx] le one E)
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hR : Γ ⊢[PRAAx] le one R) (hz : Γ ⊢[PRAAx] le S (R*height j (S*H)))
    (hM : Γ ⊢[PRAAx] le (minimum E) M)
    (hp : Γ ⊢[PRAAx] le (phaseFloor M q J H S j E) p)
    (hK : Γ ⊢[PRAAx] le (weightFloor M q J H S j E p) K) :
    let T := S*E
    Γ ⊢[PRAAx] lower (target q M K p (T+S) T (j*E) (T*H) T) one (two*compactCap q J H R) := by
  apply correction_from_head M q J H S j E p K _ hq hS hE
    (positive_product _ _ (le_trans Common.one_le_two (le_add_right two _)) hR) hM hp hK
  exact PrincipalNonzeroOrdinateUpper.shifted_head_compact _ q J H S j E K p R hq hS hE hj hH hR hz

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalNonzeroCorrectionLower
