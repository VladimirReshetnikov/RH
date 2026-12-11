import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryRealLLogBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPrincipalRealValueAlignment
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRealAxisHead
import IPRADerivations.Analysis.Euler.Integration.Decay.Damping.GaussianEulerWeightedHalfDecay
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerWithError
import IPRADerivations.Core.OrderTactics

/-! The actual principal raw head grows at the reciprocal distance
from the pole, using its original cofinal agreement with the report. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrincipalRealLBound

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (qmul canonical canonical_congr ofGaussian_canonical positive_product)
open GaussianRationalLowerBounds (lower lower_congr lower_from_representation product_lower)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_represents radius_numerator_norm)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianDyadicRowTail (cutoff)
open PrincipalTaylorCommonRowError (rawHead)
open PrincipalTaylorStageAgreement (queryStage)
open PrincipalPrescribedCofinalComparison (length phaseFloor weightFloor)
open PrimeRemainderPrincipalLogDerivative (reportStage)
open PrimeRemainderPrincipalRealLogDerivative (value report_floor collarScale poleDenominator)
open PrimeRemainderPrincipalRealValueAlignment (report_against_raw_product witnessLength)
open PrimeRemainderPrincipalPrescribedReal (tailCost)
open RawCharacterDyadicRate (gap)
open CountedDiskMercatorRadialTelescope (logSample)
open OrdinaryRealLLogBounds (log_dyadic_lower)
open CountedDiskDyadicLog (scaled logTwo)
open RationalArgmin (rationalLE)
open RationalArithmetic (add)
open GaussianEuclideanDistanceName (fraction)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def poleClock (q : PTm n) : PTm n := binaryLength (num 8*poleDenominator q)

def witness (q J B : PTm n) : PTm n := witnessLength (poleClock q) q J (B+one)

private theorem undo_pole_factor (w B D : PTm n) (hc : Γ ⊢[PRAAx] canonical w)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] lower (qmul (radiusPoint one B) w) one D) :
    Γ ⊢[PRAAx] lower w B D := by
  have scaled : Γ ⊢[PRAAx] lower (radiusPoint B one) B one :=
    lower_from_representation _ _ _ _ _ (le_refl _) (le_refl _) (radius_represents _ _ (le_refl _))
      (le_congr (.eqRefl _) ((congrMul (.eqRefl _) (radius_numerator_norm B)).eqTrans (by ipra_ring)).eqSymm
        (le_refl _))
  let a := radiusPoint B one
  let b := radiusPoint one B
  have inv := GaussianEulerWeightedHalfDecay.radius_reciprocal one B (le_refl _) hB
  have read : Γ ⊢[PRAAx] qmul a (qmul b w) ≐ w :=
    (qmul_associative a b w).eqSymm.eqTrans
      ((qmul_congr inv (.eqRefl _)).eqTrans ((qmul_commutative _ _).eqTrans (qmul_one_right _ hc)))
  exact lower_congr read (Common.mul_one_right B) (one_mul D)
    (product_lower _ _ B one one D (le_refl _) hD scaled h)

/-- When the report and raw clocks pay the original comparison,
the principal raw head at (1+1/B) is at least (B/(16q)). -/
theorem raw_bound (q J B t steps K p : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hB : Γ ⊢[PRAAx] le one B)
    (near : Γ ⊢[PRAAx] le (collarScale q J) B)
    (hP : Γ ⊢[PRAAx] le (num 7) p)
    (hShell : Γ ⊢[PRAAx] le (tailCost B*unit (poleClock q)) (unit t))
    (hN : Γ ⊢[PRAAx] le (cutoff B t) (length q J (witness q J B) steps))
    (hp : Γ ⊢[PRAAx] le (phaseFloor q J (witness q J B) steps (B+one) B zero zero B) p)
    (hK : Γ ⊢[PRAAx] le (weightFloor q J (witness q J B) p B) K) :
    Γ ⊢[PRAAx] lower (rawHead (cutoff B t) q K p (B+one) B zero zero B) B (two*poleDenominator q) := by
  let r := poleClock q
  let u := queryStage q J r (B+one) zero zero
  let F := value q J (reportStage q J u) (B+one) B
  let W := rawHead (cutoff B t) q K p (B+one) B zero zero B
  let D := poleDenominator q
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ (by ipra_le!) hq
  have hD' := positive_product _ _ Common.one_le_two hD
  have h4 : Γ ⊢[PRAAx] le (B+one) (num 4*B) := by ipra_le! with [hB]
  have right : Γ ⊢[PRAAx] gap B (B+one) B :=
    .andI (le_add_right _ _) (le_congr (by ipra_ring) (.eqRefl _) (le_refl _))
  have floor := report_floor q J u B one hq hB h4 (le_congr (Common.mul_one_right _).eqSymm (.eqRefl _) near)
  have close := report_against_raw_product r q J u steps K p B one B t hq hB h4 hP hB right
    (le_refl _) hShell hN hp hK
  have pay : Γ ⊢[PRAAx] le (num 4*(two*D)) (one*unit r) :=
    le_congr (by dsimp only [D]; ipra_ring) (one_mul _).eqSymm (binary_length_correct (num 8*D)).andE₁
  have delta : Γ ⊢[PRAAx] distanceBounded F (qmul (radiusPoint one B) W) one (two*D) :=
    distance_radius_mono _ _ _ _ _ _ (unit_positive r) hD' pay close
  have margin := PrincipalRawPoleSample.lower_weaken F (one+one) (two*D) one D hD' hD
    (le_congr (by ipra_ring) (.eqRefl _) (le_refl _)) floor
  have product := lower_after_error _ _ one one (two*D) (le_refl _) hD' margin delta
  have rawEq := PrincipalRealAxisHead.raw_head q K p (B+one) B zero zero B (cutoff B t) hq hB (Prf.eqRefl zero)
  have canonicalW : Γ ⊢[PRAAx] canonical W :=
    canonical_congr rawEq (ofGaussian_canonical _ _ (unit_positive K))
  exact undo_pole_factor W B (two*D) canonicalW hB hD' product

/-- Choosing the strict-right denominator large enough yields a
growing lower bound on the original principal logarithm. -/
theorem principal_log_lower (s q J B m t steps K p : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hB : Γ ⊢[PRAAx] le one B)
    (near : Γ ⊢[PRAAx] le (collarScale q J) B)
    (large : Γ ⊢[PRAAx] le (two*poleDenominator q*unit m) B)
    (hP : Γ ⊢[PRAAx] le (num 7) p)
    (hShell : Γ ⊢[PRAAx] le (tailCost B*unit (poleClock q)) (unit t))
    (hN : Γ ⊢[PRAAx] le (cutoff B t) (length q J (witness q J B) steps))
    (hp : Γ ⊢[PRAAx] le (phaseFloor q J (witness q J B) steps (B+one) B zero zero B) p)
    (hK : Γ ⊢[PRAAx] le (weightFloor q J (witness q J B) p B) K) :
    let W := rawHead (cutoff B t) q K p (B+one) B zero zero B
    Γ ⊢[PRAAx] lower W (unit m) one ⋏
      rationalLE (scaled (two*m) (logTwo s))
        (add (fstT (logSample s W)) (fraction (num 4+num 4*m) (unit s))) := by
  intro W
  have raw := raw_bound q J B t steps K p hq hB near hP hShell hN hp hK
  have hD : Γ ⊢[PRAAx] le one (two*poleDenominator q) :=
    positive_product _ _ Common.one_le_two (positive_product _ _ (by ipra_le!) hq)
  have lowerW := PrincipalRawPoleSample.lower_weaken W (unit m) one B (two*poleDenominator q)
    (le_refl _) hD (le_congr (mul_comm _ _) (Common.mul_one_right _).eqSymm large) raw
  exact .andI lowerW (log_dyadic_lower s W m lowerW)

#print axioms principal_log_lower

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrincipalRealLBound
