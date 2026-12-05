import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPhysicalTaylorTail
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderOriginalGermJet

/-! An explicit physical Taylor polynomial and a uniform cubic-mesh
truncation error for each actual original chart. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderOriginalTaylorTail

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate qzero positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalLowerBounds (lower)
open GaussianDominantPairAlgebra (radiusPoint)
open QuarticTaylorBudgets (termCountFor termCountFor_positive coefficientPrecisionFor strictBinaryLength strictBinaryLength_positive anchor_positive)
open QuarticTaylorCoefficientProgram (anchor)
open PrimeRemainderPoleDerivativeChart (principalNumerator principalDenominator principalPairCap principal_pair_coefficients
  principal_denominator_floor retainedNumerator retainedDenominator retainedPairCap retained_pair_coefficients
  slope_length value_length)
open PrimeRemainderOriginalGermJet (principalStage principalJet principalThreshold retainedJet retainedThreshold
  retained_named_denominator_floor)
open PrimeRemainderPhysicalTaylorTail (physicalTruncation physical_truncation_length physicalTailCap physical_jet_sample_tail_block)
open RetainedTaylorEvaluationName (clock)
open GeneratedExponentTables (count)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem degree_ge_stage (q J k : PTm n) :
    Γ ⊢[PRAAx] le k (pred (termCountFor q J k)) := by
  let a := anchor J
  let ν := pw two (num 7)*a
  let f := strictBinaryLength (two*(pw two (num 11)*succ q*pw (succ a) two)*ν)
  have νp : Γ ⊢[PRAAx] le one ν := positive_product _ _ (pw_one_le (Common.one_le_succ one) _) (anchor_positive J)
  have fpos : Γ ⊢[PRAAx] le one f := strictBinaryLength_positive _
  have low : Γ ⊢[PRAAx] lt k (termCountFor q J k) :=
    le_trans (le_congr (by ipra_ring) (.eqRefl (k+f)) (add_le_add_left k fpos))
      (le_congr (one_mul (k+f)) (.eqRefl _) (mul_le_mul_right (k+f) νp))
  exact Order.le_of_lt_succ
    (lt_congr (.eqRefl _) (Common.pos_of_one_le (termCountFor_positive q J k)) low)

def principalTruncation (q J L K : PTm n) : PTm n :=
  let k := principalStage q J L
  let d := pred (termCountFor q J k)
  physicalTruncation (principalNumerator q J k) (principalDenominator q J k) (pred d) d (num 16) K

theorem principal_truncation_length (q J L K : PTm n) :
    Γ ⊢[PRAAx] length (principalTruncation q J L K) ≐ succ K :=
  physical_truncation_length _ _ _ _ _ _

/-- The same principal Taylor polynomial works at every sample in the
block, with error of order K+1 in the physical step. -/
theorem principal_block_tail (q J L a g G K : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hL : Γ ⊢[PRAAx] le (num 8) L) (ha : Γ ⊢[PRAAx] le one a)
    (hk : Γ ⊢[PRAAx] le K (principalStage q J L)) (hg : Γ ⊢[PRAAx] le g G)
    (ht : Γ ⊢[PRAAx] le (G*principalThreshold q J) (pw a (num 3))) :
    Γ ⊢[PRAAx] distanceBounded (principalJet q J L a g K zero)
      (evaluate (principalTruncation q J L K) (radiusPoint g (pw a (num 3))))
      (physicalTailCap (principalPairCap q J) (num 8*q) (num 16) G K) (pw (pw a (num 3)) (succ K)) := by
  let k := principalStage q J L
  let d := pred (termCountFor q J k)
  let D := num 8*q
  have hD := positive_product (num 8) q (Common.one_le_succ (num 7)) hq
  have h₀ : Γ ⊢[PRAAx] lower (evaluate (principalDenominator q J k) qzero) one D :=
    PrincipalRawPoleSample.lower_weaken _ one D (num 3) D hD hD
      (Common.mul_le_mul (Common.one_le_succ (num 2)) (le_refl D)) (principal_denominator_floor q J L hq hL)
  have hd := le_trans hk (degree_ge_stage q J k)
  have kp : Γ ⊢[PRAAx] le K (succ (pred d)+succ d) :=
    le_trans (le_trans hd (le_succ_self d)) (le_add_left (succ d) (succ (pred d)))
  have kq : Γ ⊢[PRAAx] le K (succ (succ d)) := le_trans hd (le_trans (le_succ_self d) (le_succ_self (succ d)))
  have caps := principal_pair_coefficients q J k hq
  exact physical_jet_sample_tail_block (principalNumerator q J k) (principalDenominator q J k)
    (pred d) d (num 16) a g G (principalPairCap q J) D K (slope_length _ _ _) (value_length _ _)
    caps.andE₁ caps.andE₂ (Common.one_le_succ (num 15)) ha hD h₀ kp kq hg ht

def retainedTruncation (q o J s K : PTm n) : PTm n :=
  let k := clock s
  let v := coefficientPrecisionFor q J k
  let d := pred (termCountFor q J k)
  physicalTruncation (retainedNumerator q o J k v) (retainedDenominator q o J k v) (pred d) d (num 256) K

theorem retained_truncation_length (q o J s K : PTm n) :
    Γ ⊢[PRAAx] length (retainedTruncation q o J s K) ≐ succ K :=
  physical_truncation_length _ _ _ _ _ _

/-- The retained original chart has the same physical block error, using
its own coefficient budget and paid real-center denominator. -/
theorem retained_block_tail (q o J s a g G K : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hs : Γ ⊢[PRAAx] le (RetainedAxisCenter.centerClock q o J) s) (ha : Γ ⊢[PRAAx] le one a)
    (hk : Γ ⊢[PRAAx] le K s) (hg : Γ ⊢[PRAAx] le g G)
    (ht : Γ ⊢[PRAAx] le (G*retainedThreshold q J) (pw a (num 3))) :
    Γ ⊢[PRAAx] distanceBounded (retainedJet q o J s a g K zero)
      (evaluate (retainedTruncation q o J s K) (radiusPoint g (pw a (num 3))))
      (physicalTailCap (retainedPairCap q J) (RetainedAxisCenter.centerDenominator q J) (num 256) G K)
        (pw (pw a (num 3)) (succ K)) := by
  let k := clock s
  let v := coefficientPrecisionFor q J k
  let d := pred (termCountFor q J k)
  have hD := RetainedAxisCenter.denominator_positive (Γ := Γ) q J
  have h₀ := retained_named_denominator_floor q o J s hq ho hs
  have hd := le_trans (le_trans hk (RetainedTaylorEvaluationName.clock_cofinal s)) (degree_ge_stage q J k)
  have kp : Γ ⊢[PRAAx] le K (succ (pred d)+succ d) :=
    le_trans (le_trans hd (le_succ_self d)) (le_add_left (succ d) (succ (pred d)))
  have kq : Γ ⊢[PRAAx] le K (succ (succ d)) := le_trans hd (le_trans (le_succ_self d) (le_succ_self (succ d)))
  have caps := retained_pair_coefficients q o J k v hq ho (RetainedTaylorOuterBudget.cycle_floor_le_coefficient_precision q J k)
  exact physical_jet_sample_tail_block (retainedNumerator q o J k v) (retainedDenominator q o J k v)
    (pred d) d (num 256) a g G (retainedPairCap q J) (RetainedAxisCenter.centerDenominator q J) K
    (slope_length _ _ _) (value_length _ _) caps.andE₁ caps.andE₂ (Common.one_le_succ (num 255)) ha
    hD h₀ kp kq hg ht

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderOriginalTaylorTail
