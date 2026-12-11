import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryEulerCorrectionUniform
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryRetainedRealLSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryPrincipalRealLSchedule

/-! The principal and retained bounds for the original factorial products
at a shared cutoff and observation schedule. -/

set_option autoImplicit false
set_option maxRecDepth 1024

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryEulerScheduledCorrection

open_ipra
open LeanProofs.IPRA.Analysis
open Products (fact)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianRationalHorner (qadd)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_radius_mono_same)
open GaussianEuclideanDistanceName (fraction)
open RationalArgmin (rationalLE)
open RationalArithmetic (add)
open GeneratedExponentTables (count)
open FactorialLevelEulerProduct (modulus)
open CountedDiskMercatorRadialTelescope (logSample)
open CountedDiskDyadicLog (scaled logTwo)
open PrimeRemainderPrincipalRealLogDerivative (collarScale poleDenominator)
open PrimeWindowNearOneRawBound (growthRadius growthCap)
open PrimeWindowFixedConductorGuard (threshold)
open OrdinaryRealLLogBounds (logCap)
open OrdinaryEulerCorrectionUniform (correctionBudget correction_pair_bounded)
open OrdinaryEulerPrimeCutoff (primeLinearSum retained_prime_sum principal_prime_sum)
open OrdinaryEulerFactorMargins (retained_near_rows principal_near_rows correction_log_linear)
open CharacterRootPhaseCutoffs (phasePrecisionFloor productBudget)
open OrdinaryRetainedRealLSchedule (scheduled_retained valueClock tableClock retiming_floor)
open OrdinaryPrincipalRealLSchedule (scheduled_principal_at_root rawStage phaseClock rootClock)
open GaussianDyadicRowTail (cutoff)
open PrincipalTaylorCommonRowError (rawHead)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def commonRoot (r M : PTm n) := r+binaryLength (succ M)

ipra_subst commonRoot [GaussianRootSchedule.subst_binaryLength]

private theorem retiming_paid (r M : PTm n) : Γ ⊢[PRAAx] le (succ M) (unit (commonRoot r M)) :=
  le_trans (binary_length_correct (succ M)).andE₁
    (GaussianExponentialReference.unit_monotone (le_add_left (binaryLength (succ M)) r))

/-- Every retained correction is bounded by the uniform nonprincipal log cap
and the shared Euler linearization budget. -/
theorem retained_correction_bound (p r q M o J B X c : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q)) (hqM : Γ ⊢[PRAAx] le q M)
    (hX : Γ ⊢[PRAAx] le one X) (hThreshold : Γ ⊢[PRAAx] le (threshold q J) X)
    (hXB : Γ ⊢[PRAAx] le X B) (hGrowth : Γ ⊢[PRAAx] le (growthRadius q one) B)
    (hr : Γ ⊢[PRAAx] le (OrdinaryRetainedRealLBound.rawClock q X+num 16) r)
    (hM : Γ ⊢[PRAAx] le (RawCharacterFractionalLogTail.stage (RawCharacterFractionalLogName.tailIndex r zero B) zero B) M)
    (hp : Γ ⊢[PRAAx] le (succ (modulus q M)) (unit p))
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor (commonRoot r M)) c) :
    Γ ⊢[PRAAx] bounded (primeLinearSum q o c (commonRoot r M) (succ B) B M)
      (correctionBudget+logCap (growthCap q one) (two*X)) one := by
  let Q := modulus q M
  let S := tableClock r q M o B
  let Z := ChangedLevelNamedFactorTable.table S q (fact M) o (succ B) B zero zero B
  let w := logSample p (OrdinaryRetainedRealLBound.rawValue (valueClock r q M o B) q o B)
  let t := commonRoot r M
  let v := primeLinearSum q o c t (succ B) B M
  have bounds := scheduled_retained p r q M o J B X hq ho hX hThreshold hXB hGrowth hr hM
  have hB := le_trans hX hXB
  have exponent : Γ ⊢[PRAAx] le B (succ B) := LeanProofs.IPRA.le_succ_self B
  have hT : Γ ⊢[PRAAx] le t S := retiming_floor r q M o B hq hqM
  have h16 : Γ ⊢[PRAAx] le (num 16) r := le_trans (le_add_left _ _) hr
  have h16t : Γ ⊢[PRAAx] le (num 16) t := le_trans h16 (le_add_right _ _)
  have h14t : Γ ⊢[PRAAx] le (num 14) t := le_trans (by ipra_le!) h16t
  have lines := correction_log_linear p Q Z
    (retained_near_rows S q (fact M) o (succ B) B B hq ho hB exponent hB (le_trans h16t hT))
  have primes := retained_prime_sum S q M o c t (succ B) B B t hq hqM ho hB exponent hB h14t hT hc (le_refl t)
  have both : Γ ⊢[PRAAx] bounded (qadd w v) correctionBudget one :=
    correction_pair_bounded _ _ _ _ (succ Q) (succ M) r p t hp (retiming_paid r M) bounds.andE₂.andE₂ lines primes
  exact GaussianRationalReciprocal.bound_congr
    (GaussianRationalSyntheticDivision.qadd_sub_cancel w v (GaussianRationalFiniteSum.sum_canonical _ _ _))
    (.eqRefl _) (.eqRefl _)
    (MetricTactics.bounded_difference_same (le_refl one) both bounds.andE₂.andE₁)

/-- At the same shared cutoff the principal pole supplies a growing real log,
with the identical correction budget. -/
theorem principal_correction_bound (p r q M J B m c K : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hqM : Γ ⊢[PRAAx] le q M) (hB : Γ ⊢[PRAAx] le one B)
    (near : Γ ⊢[PRAAx] le (collarScale q J) B)
    (large : Γ ⊢[PRAAx] le (two*poleDenominator q*unit m) B)
    (hM : Γ ⊢[PRAAx] le (PrincipalFactorialEulerAccuracy.minimum r B) M)
    (hr : Γ ⊢[PRAAx] le two r) (hK : Γ ⊢[PRAAx] le (rootClock r q J M B) K)
    (hLater : Γ ⊢[PRAAx] le (commonRoot r M) K)
    (hp : Γ ⊢[PRAAx] le (succ (modulus q M)) (unit p)) :
    let t := commonRoot r M
    let c₀ := phaseClock r q J M B
    let w := logSample p (rawHead (cutoff B (rawStage r q M B)) q K c₀ (B+one) B zero zero B)
    Γ ⊢[PRAAx] rationalLE (scaled (two*m) (logTwo p))
        (add (fstT w) (fraction (num 4+num 4*m) (unit p))) ⋏
      bounded (qadd w (primeLinearSum q (count q) c t (B+one) B M)) correctionBudget one := by
  intro t c₀ w
  let Q := modulus q M
  let Z := PrincipalPrimeFactorTable.table q (fact M) K c₀ (B+one) B zero zero B
  let f := OrdinaryInvolutionFactorialLog.factorLogSum p Q Z
  let C : PTm n := two*(productBudget+two)
  have bounds := scheduled_principal_at_root p r q J M B m K hq hB near large hM hr hK
  have exponent : Γ ⊢[PRAAx] le B (B+one) := le_add_right _ _
  have lines := correction_log_linear p Q Z (principal_near_rows q (fact M) K c₀ (B+one) B B hB exponent hB)
  have prime := principal_prime_sum q M K c₀ c t (B+one) B B t hq hqM hB hB hLater (le_refl t)
  have retime : Γ ⊢[PRAAx] distanceBounded (OrdinaryEulerFactorMargins.factorLinearSum Q Z)
      (primeLinearSum q (count q) c t (B+one) B M) (succ M*C) (unit t) := by
    exact distance_radius_mono_same (unit_positive t) (mul_le_mul_left (succ M) (by dsimp only [C]; ipra_le!)) prime
  have exactPair : Γ ⊢[PRAAx] bounded (qadd w f)
      (num 48*unit p+(num 72+num 5*succ Q)*unit r) (unit r*unit p) := by
    apply GaussianCoefficientNameBounds.bounded_radius_mono_same
      (RationalAlgebra.positive_product (unit_positive r) (unit_positive p)) _ bounds.andE₂.andE₂
    exact Common.add_le_add (mul_le_mul_right _ (by ipra_le!)) (le_refl _)
  exact .andI bounds.andE₂.andE₁
    (correction_pair_bounded _ _ _ _ (succ Q) (succ M) r p t hp (retiming_paid r M) exactPair lines retime)

#print axioms retained_correction_bound
#print axioms principal_correction_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryEulerScheduledCorrection
