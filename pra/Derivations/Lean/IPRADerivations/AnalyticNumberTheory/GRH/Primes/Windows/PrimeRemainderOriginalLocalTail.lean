import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPhysicalLocalTail
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderOriginalGermJet

/-! The positive-centered Taylor remainder for the two actual original
chart schedules, with independently paid fine nodes. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderOriginalLocalTail

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate qzero positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalLowerBounds (lower)
open GaussianDominantPairAlgebra (radiusPoint)
open QuarticTaylorBudgets (termCountFor coefficientPrecisionFor)
open PrimeRemainderPoleDerivativeChart (principalNumerator principalDenominator principalPairCap principal_pair_coefficients
  principal_denominator_floor retainedNumerator retainedDenominator retainedPairCap retained_pair_coefficients
  slope_length value_length)
open PrimeRemainderOriginalGermJet (principalStage principalThreshold retainedThreshold retained_named_denominator_floor)
open PrimeRemainderPhysicalLocalTail (normalizedLocalPoint physicalLocalTruncation
  local_truncation_length physical_local_tail_block fineThreshold fineTailCap)
open PrimeRemainderPhysicalGermScale (scaledJetAt)
open RetainedTaylorEvaluationName (clock)
open GeneratedExponentTables (count)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def principalLocalTruncation (q J L a g K : PTm n) : PTm n :=
  let k := principalStage q J L
  let d := pred (termCountFor q J k)
  physicalLocalTruncation (principalNumerator q J k) (principalDenominator q J k) (pred d) d (num 16) a g K

def principalLocalJet (q J L a g S j K : PTm n) : PTm n :=
  let k := principalStage q J L
  let d := pred (termCountFor q J k)
  scaledJetAt (principalNumerator q J k) (principalDenominator q J k) (pred d) d (num 16)
    (normalizedLocalPoint (num 16) a g S j) K zero

theorem principal_local_length (q J L a g K : PTm n) :
    Γ ⊢[PRAAx] length (principalLocalTruncation q J L a g K) ≐ succ K :=
  local_truncation_length _ _ _ _ _ _ _ _

/-- Every paid fine node of the original principal chart is approximated
by the same local degree-K polynomial at physical center g/a³. -/
theorem principal_local_block_tail (q J L a g S j T K : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hL : Γ ⊢[PRAAx] le (num 8) L) (ha : Γ ⊢[PRAAx] le one a) (hS : Γ ⊢[PRAAx] le one S)
    (hk : Γ ⊢[PRAAx] le K (pred (termCountFor q J (principalStage q J L))))
    (centerPay : Γ ⊢[PRAAx] le (g*principalThreshold q J) (pw a (num 3)))
    (hj : Γ ⊢[PRAAx] le j T)
    (finePay : Γ ⊢[PRAAx] le (T*fineThreshold (principalPairCap q J) (num 8*q) (num 16)) S) :
    Γ ⊢[PRAAx] distanceBounded (principalLocalJet q J L a g S j K)
      (evaluate (principalLocalTruncation q J L a g K) (radiusPoint j S))
      (fineTailCap (principalPairCap q J) (num 8*q) (num 16) T K) (pw S (succ K)) := by
  let k := principalStage q J L
  let d := pred (termCountFor q J k)
  let D := num 8*q
  have hD := positive_product (num 8) q (Common.one_le_succ (num 7)) hq
  have floor : Γ ⊢[PRAAx] lower (evaluate (principalDenominator q J k) qzero) one D :=
    PrincipalRawPoleSample.lower_weaken _ one D (num 3) D hD hD
      (Common.mul_le_mul (Common.one_le_succ (num 2)) (le_refl D)) (principal_denominator_floor q J L hq hL)
  have kp : Γ ⊢[PRAAx] le K (succ (pred d)+succ d) :=
    le_trans (le_trans hk (le_succ_self d)) (le_add_left (succ d) (succ (pred d)))
  have kq : Γ ⊢[PRAAx] le K (succ (succ d)) := le_trans hk (le_trans (le_succ_self d) (le_succ_self (succ d)))
  have caps := principal_pair_coefficients q J k hq
  exact (physical_local_tail_block (principalNumerator q J k) (principalDenominator q J k) (pred d) d
    (num 16) a g S j T (principalPairCap q J) D K (slope_length _ _ _) (value_length _ _)
    caps.andE₁ caps.andE₂ (Common.one_le_succ (num 15)) ha hS hD floor kp kq centerPay hj finePay).andE₂

def retainedLocalTruncation (q o J s a g K : PTm n) : PTm n :=
  let k := clock s
  let v := coefficientPrecisionFor q J k
  let d := pred (termCountFor q J k)
  physicalLocalTruncation (retainedNumerator q o J k v) (retainedDenominator q o J k v) (pred d) d (num 256) a g K

def retainedLocalJet (q o J s a g S j K : PTm n) : PTm n :=
  let k := clock s
  let v := coefficientPrecisionFor q J k
  let d := pred (termCountFor q J k)
  scaledJetAt (retainedNumerator q o J k v) (retainedDenominator q o J k v) (pred d) d (num 256)
    (normalizedLocalPoint (num 256) a g S j) K zero

theorem retained_local_length (q o J s a g K : PTm n) :
    Γ ⊢[PRAAx] length (retainedLocalTruncation q o J s a g K) ≐ succ K :=
  local_truncation_length _ _ _ _ _ _ _ _

/-- The retained named clock supplies its denominator margin independently
of the fine step and of the Taylor order. -/
theorem retained_local_block_tail (q o J s a g S j T K : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hs : Γ ⊢[PRAAx] le (RetainedAxisCenter.centerClock q o J) s)
    (ha : Γ ⊢[PRAAx] le one a) (hS : Γ ⊢[PRAAx] le one S)
    (hk : Γ ⊢[PRAAx] le K (pred (termCountFor q J (clock s))))
    (centerPay : Γ ⊢[PRAAx] le (g*retainedThreshold q J) (pw a (num 3)))
    (hj : Γ ⊢[PRAAx] le j T)
    (finePay : Γ ⊢[PRAAx] le (T*fineThreshold (retainedPairCap q J) (RetainedAxisCenter.centerDenominator q J) (num 256)) S) :
    Γ ⊢[PRAAx] distanceBounded (retainedLocalJet q o J s a g S j K)
      (evaluate (retainedLocalTruncation q o J s a g K) (radiusPoint j S))
      (fineTailCap (retainedPairCap q J) (RetainedAxisCenter.centerDenominator q J) (num 256) T K) (pw S (succ K)) := by
  let k := clock s
  let v := coefficientPrecisionFor q J k
  let d := pred (termCountFor q J k)
  let D := RetainedAxisCenter.centerDenominator q J
  have hD := RetainedAxisCenter.denominator_positive (Γ := Γ) q J
  have floor := retained_named_denominator_floor q o J s hq ho hs
  have kp : Γ ⊢[PRAAx] le K (succ (pred d)+succ d) :=
    le_trans (le_trans hk (le_succ_self d)) (le_add_left (succ d) (succ (pred d)))
  have kq : Γ ⊢[PRAAx] le K (succ (succ d)) := le_trans hk (le_trans (le_succ_self d) (le_succ_self (succ d)))
  have caps := retained_pair_coefficients q o J k v hq ho (RetainedTaylorOuterBudget.cycle_floor_le_coefficient_precision q J k)
  exact (physical_local_tail_block (retainedNumerator q o J k v) (retainedDenominator q o J k v) (pred d) d
    (num 256) a g S j T (retainedPairCap q J) D K (slope_length _ _ _) (value_length _ _)
    caps.andE₁ caps.andE₂ (Common.one_le_succ (num 255)) ha hS hD floor kp kq centerPay hj finePay).andE₂

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderOriginalLocalTail
