import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderOriginalLocalTail

/-! The leading coefficient caps of the actual principal and retained
local charts are uniform in the observation stages and physical center. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderOriginalLocalLeading

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalHorner (evaluate positive_product qzero)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded)
open GeneratedExponentTables (count)
open PrimeRemainderOriginalGermJet (principalStage principalThreshold retainedThreshold retained_named_denominator_floor)
open PrimeRemainderOriginalLocalTail (principalLocalTruncation retainedLocalTruncation)
open PrimeRemainderPhysicalLocalTail (physicalLeadingCap physical_local_leading_bound)
open PrimeRemainderPoleDerivativeChart (principalNumerator principalDenominator principalPairCap principal_pair_coefficients
  principal_denominator_floor retainedNumerator retainedDenominator retainedPairCap retained_pair_coefficients
  slope_length value_length)
open QuarticTaylorBudgets (coefficientPrecisionFor termCountFor)
open RetainedTaylorEvaluationName (clock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def principalLeadingCap (q J K : PTm n) : PTm n :=
  physicalLeadingCap (principalPairCap q J) (num 8*q) (num 16) K

def retainedLeadingCap (q J K : PTm n) : PTm n :=
  physicalLeadingCap (retainedPairCap q J) (RetainedAxisCenter.centerDenominator q J) (num 256) K

theorem principal_local_leading (q J L a g K : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L) (ha : Γ ⊢[PRAAx] le one a)
    (hk : Γ ⊢[PRAAx] le K (pred (termCountFor q J (principalStage q J L))))
    (centerPay : Γ ⊢[PRAAx] le (g*principalThreshold q J) (pw a (num 3))) :
    Γ ⊢[PRAAx] bounded (entry (principalLocalTruncation q J L a g K) zero) (principalLeadingCap q J K) one := by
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
  exact physical_local_leading_bound (principalNumerator q J k) (principalDenominator q J k)
    (pred d) d (num 16) a g (principalPairCap q J) D K (slope_length _ _ _) (value_length _ _)
    caps.andE₁ caps.andE₂ (Common.one_le_succ (num 15)) ha hD floor kp kq centerPay

theorem retained_local_leading (q o J s a g K : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hs : Γ ⊢[PRAAx] le (RetainedAxisCenter.centerClock q o J) s) (ha : Γ ⊢[PRAAx] le one a)
    (hk : Γ ⊢[PRAAx] le K (pred (termCountFor q J (clock s))))
    (centerPay : Γ ⊢[PRAAx] le (g*retainedThreshold q J) (pw a (num 3))) :
    Γ ⊢[PRAAx] bounded (entry (retainedLocalTruncation q o J s a g K) zero) (retainedLeadingCap q J K) one := by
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
  exact physical_local_leading_bound (retainedNumerator q o J k v) (retainedDenominator q o J k v)
    (pred d) d (num 256) a g (retainedPairCap q J) D K (slope_length _ _ _) (value_length _ _)
    caps.andE₁ caps.andE₂ (Common.one_le_succ (num 255)) ha hD floor kp kq centerPay

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderOriginalLocalLeading
