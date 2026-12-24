import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalTerminalIdentity
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.SieveInitialBound
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.CenteredEulerWeight
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SieveMultipliers
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SievePrimePrefix

/-! # A linear weight bound from finite reindexings

The first N norms must be small primes. All J rows share a multiplicity
bound. A selected row in the prefix must act trivially on the labels.
The two sum bounds, the initial column differences, the reindexings and
the terminal identity are the remaining inputs from the weighted table. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8200

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations
open DeterminantErrorSchedule (exponent mass)
open GaussianCharacteristicSensitivity (sensitivity)
open GaussianEuclideanDistanceName (fraction)
open GeneratedModels (theory)
open HarmonicUpper (sieveStep)
open ModelCompleteness (PRAModel)
open NaturalHistogram (count)
open RationalArgmin (rationalLE)
open RationalColumnDifference (gaps)
open RationalFiniteSum (sum)
open RationalMatrixAlgebra (identityMat matEq initial_column one_le_abs_det_of_identity)
open RationalPermutationMatrix (fixesAll)
open WeightedSelection (selected weight denominator)

variable {M : PRAModel} {x : M.V}

theorem sieved_weight (g W S H B : PTm 2) (N J E r d L C Z : PTm 1)
    (cut : le N J ∈ theory M x) (hd : le d C ∈ theory M x)
    (degree : le one d ∈ theory M x) (size : le one L ∈ theory M x)
    (rank : le one r ∈ theory M x) (hz : le one Z ∈ theory M x) :
    let y := (var 0 : PTm 1)
    let m := num 12*d*L
    let V := exponent (pw two (d*r)) (sensitivity r (m*Z)) C m
    let X := pw two (m*V)
    (∀ i, lt i N ∈ theory M x →
      (Primes.prime (succ (succ (inst2 g i y))) ⋏
        le (succ (succ (inst2 g i y))) (pw two L)) ∈ theory M x) →
    (∀ i, lt i J ∈ theory M x → lt (inst2 g i y) X ∈ theory M x) →
    (∀ t, lt t X ∈ theory M x → le (count g J y t) d ∈ theory M x) →
    rationalLE (sum H E y) (fraction (mass C m V) one) ∈ theory M x →
    rationalLE (sum B E y) (fraction (m*Z) one) ∈ theory M x →
    (∀ i, lt i J ∈ theory M x → ∃ (p : PTm 2) (z : PTm 1),
      sieveStep M x E m V (succ (succ (inst2 g i y))) H B
        (inst2 S i y) (inst2 S (succ i) y) r p z ∧
      (lt i N ∈ theory M x → selected M x W i y → fixesAll p r z ∈ theory M x)) →
    gaps (inst2 S zero y) r r Z ∈ theory M x →
    matEq (inst2 S J y) (identityMat r) r r ∈ theory M x →
    le (pw (weight g W N y) r) (coefficient d r Z * L * pw (denominator g N y) r) ∈ theory M x := by
  intro y m V X small fit cap reciprocal damped steps diff last
  have hm : le two m ∈ theory M x := by
    ipra_derive [degree,size]
    ipra_le [m] 10 + 12 * sl degree + 12 * 𝔞 d * sl size
  have hk := ipra_fact [hm,hz] => Common.one_le_mul _ _ (le_trans Common.one_le_two hm) hz
  refine Family.centered_weight S (multipliers g W N r m (pw two V)) W J r (m*Z) C Z
    (prime_prefix cut small fit cap) cut hd degree size rank fit cap ?_
    (fun _ hi hw => selected_adjustment g r m _ hi hw) (initial_column rank hk ?_ last) diff ?_
  · intro i hi
    obtain ⟨p,z,step,fix⟩ := steps i hi
    exact multiplier_step step fix hm reciprocal damped
  · intro hj
    obtain ⟨p,z,step,_⟩ := steps zero hj
    exact step.start damped
  · exact ipra_fact [last] => one_le_abs_det_of_identity last

#print axioms sieved_weight

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
