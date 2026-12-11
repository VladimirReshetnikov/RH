import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryPrincipalRealLBound
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryEulerFactorMargins

/-! The cofinal principal L-value bound and the factorial Euler
comparison use the same finite head, phase clock, and root clock. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrincipalRealLSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open Products (fact)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianDyadicRowTail (cutoff)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianRationalHorner (qadd)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded)
open PrincipalTaylorCommonRowError (rawHead)
open PrincipalPrescribedCofinalComparison (length phaseFloor weightFloor)
open PrimeRemainderPrincipalPrescribedReal (tailCost)
open PrimeRemainderPrincipalRealLogDerivative (poleDenominator collarScale)
open OrdinaryPrincipalRealLBound (poleClock witness principal_log_lower)
open PrincipalPrimeFactorTable (clocks)
open PrincipalFactorialEulerAccuracy (stage minimum)
open FactorialLevelEulerProduct (modulus)
open OrdinaryInvolutionFactorialLog (principal_log factorLogSum)
open CountedDiskMercatorRadialTelescope (logSample)
open CountedDiskDyadicLog (scaled logTwo)
open RationalArgmin (rationalLE)
open RationalArithmetic (add)
open GaussianEuclideanDistanceName (fraction)
open RawCharacterDyadicRate (gap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rawStage (r q M B : PTm n) := stage r M B+(poleClock q+binaryLength (tailCost B))

def phaseClock (r q J M B : PTm n) :=
  let t := rawStage r q M B
  let H := cutoff B t
  phaseFloor q J (witness q J B) (t*B) (B+one) B zero zero B+
    (stage r M B+binaryLength (H*num 316)+num 7)

def rootClock (r q J M B : PTm n) :=
  let H := cutoff B (rawStage r q M B)
  let p := phaseClock r q J M B
  weightFloor q J (witness q J B) p B+clocks (modulus q M) H p (B+one) B zero zero B

/-- The pole and factorial comparisons stay valid at a later root
clock, with the same finite prefix and phase observation. -/
theorem scheduled_principal_at_root (s r q J M B m K : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hB : Γ ⊢[PRAAx] le one B)
    (near : Γ ⊢[PRAAx] le (collarScale q J) B)
    (large : Γ ⊢[PRAAx] le (two*poleDenominator q*unit m) B)
    (hM : Γ ⊢[PRAAx] le (minimum r B) M) (hr : Γ ⊢[PRAAx] le two r)
    (hLater : Γ ⊢[PRAAx] le (rootClock r q J M B) K) :
    let t := rawStage r q M B
    let H := cutoff B t
    let p := phaseClock r q J M B
    let W := rawHead H q K p (B+one) B zero zero B
    let Q := modulus q M
    let Z := PrincipalPrimeFactorTable.table q (fact M) K p (B+one) B zero zero B
    Γ ⊢[PRAAx] lower W (unit m) one ⋏
      rationalLE (scaled (two*m) (logTwo s))
        (add (fstT (logSample s W)) (fraction (num 4+num 4*m) (unit s))) ⋏
      bounded (qadd (logSample s W) (factorLogSum s Q Z))
        (num 24*unit s+(num 72+num 5*succ Q)*unit r) (unit r*unit s) := by
  intro t H p W Q Z
  let U := poleClock q
  let Bc := binaryLength (tailCost B)
  let L := witness q J B
  let steps := t*B
  have hu : Γ ⊢[PRAAx] le (U+Bc) t := le_add_left _ _
  have hShell : Γ ⊢[PRAAx] le (tailCost B*unit U) (unit t) :=
    le_trans (le_congr (mul_comm _ _) (pw_add two U Bc).eqSymm
      (mul_le_mul_left (unit U) (binary_length_correct (tailCost B)).andE₁)) (unit_monotone hu)
  have span : Γ ⊢[PRAAx] le steps (two*(PrincipalPrescribedCofinalComparison.shell q J L+steps)) :=
    le_trans (le_add_left _ _) (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ Common.one_le_two))
  have hN : Γ ⊢[PRAAx] le H (length q J L steps) :=
    le_trans (unit_monotone span) (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ hq))
  have hP : Γ ⊢[PRAAx] le (num 7) p := by
    dsimp only [p, phaseClock]
    ipra_le!
  have bounds := principal_log_lower s q J B m t steps K p hq hB near large hP hShell hN
    (le_add_right _ _) (le_trans (le_add_right _ _) hLater)
  have low : Γ ⊢[PRAAx] lower W one one :=
    PrincipalRawPoleSample.lower_weaken W one one (unit m) one (le_refl _) (le_refl _)
      (le_congr (Common.mul_one_right _).eqSymm (Common.mul_one_right _).eqSymm (unit_positive m)) bounds.andE₁
  have hL : Γ ⊢[PRAAx] le (PrincipalFactorialEulerAccuracy.length r M B) H :=
    unit_monotone (mul_le_mul_right B (le_add_right (stage r M B) (U+Bc)))
  have right : Γ ⊢[PRAAx] gap B (B+one) B :=
    .andI (le_add_right _ _) (le_congr (by ipra_ring) (.eqRefl _) (le_refl _))
  have margins := OrdinaryEulerFactorMargins.principal_margins q (fact M) K p (B+one) B B hB (le_add_right _ _) hB
  have log := principal_log r s q M H K p (B+one) B zero zero B B one (num 4) hq hB hB hB right hM hL
    (le_add_left _ _) (le_trans (le_add_left _ _) hLater) hr (le_refl _) (by ipra_le!) low margins
  exact .andI bounds.andE₁ (.andI bounds.andE₂ log)

/-- The computed clocks pay the lower bound at (1+1/B) and the
literal factorial Euler logarithm at that same raw head. -/
theorem scheduled_principal (s r q J M B m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hB : Γ ⊢[PRAAx] le one B)
    (near : Γ ⊢[PRAAx] le (collarScale q J) B)
    (large : Γ ⊢[PRAAx] le (two*poleDenominator q*unit m) B)
    (hM : Γ ⊢[PRAAx] le (minimum r B) M) (hr : Γ ⊢[PRAAx] le two r) :
    let t := rawStage r q M B
    let H := cutoff B t
    let p := phaseClock r q J M B
    let K := rootClock r q J M B
    let W := rawHead H q K p (B+one) B zero zero B
    let Q := modulus q M
    let Z := PrincipalPrimeFactorTable.table q (fact M) K p (B+one) B zero zero B
    Γ ⊢[PRAAx] lower W (unit m) one ⋏
      rationalLE (scaled (two*m) (logTwo s))
        (add (fstT (logSample s W)) (fraction (num 4+num 4*m) (unit s))) ⋏
      bounded (qadd (logSample s W) (factorLogSum s Q Z))
        (num 24*unit s+(num 72+num 5*succ Q)*unit r) (unit r*unit s) :=
  scheduled_principal_at_root s r q J M B m (rootClock r q J M B) hq hB near large hM hr (le_refl _)

#print axioms scheduled_principal_at_root

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrincipalRealLSchedule
