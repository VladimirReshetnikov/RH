import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.RankedMass
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SievedEulerWeight

/-! # The linear Euler weight estimate with a ranked table

The table has space for CX rows up to cutoff X. A row of size u at
position i needs i < Cu. Empty positions may use u = X and zero weights.
Only the initial column differences require a comparison across labels. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations
open BinaryDamping (ranked)
open DeterminantErrorSchedule (exponent)
open GaussianCharacteristicSensitivity (sensitivity)
open GeneratedModels (theory)
open HarmonicUpper (sieveStep ranked_mass)
open ModelCompleteness (PRAModel)
open NaturalHistogram (count)
open RationalColumnDifference (gaps)
open RationalMatrixAlgebra (identityMat matEq)
open RationalPermutationMatrix (fixesAll)
open WeightedSelection (selected weight denominator)

variable {M : PRAModel} {x : M.V}

theorem ranked_weight (g W S H B : PTm 2) (N J r d L C Z : PTm 1)
    (cut : le N J ∈ theory M x) (hd : le d C ∈ theory M x)
    (degree : le one d ∈ theory M x) (size : le one L ∈ theory M x)
    (rank : le one r ∈ theory M x) (hz : le (num 3*C) Z ∈ theory M x) :
    let y := (var 0 : PTm 1)
    let m := num 12*d*L
    let V := exponent (pw two (d*r)) (sensitivity r (m*Z)) C m
    let X := pw two (m*V)
    (∀ i, lt i N ∈ theory M x →
      (Primes.prime (succ (succ (inst2 g i y))) ⋏
        le (succ (succ (inst2 g i y))) (pw two L)) ∈ theory M x) →
    (∀ i, lt i J ∈ theory M x → le (succ (succ (inst2 g i y))) X ∈ theory M x) →
    (∀ t, lt t X ∈ theory M x → le (count g J y t) d ∈ theory M x) →
    ranked M x H B C m V y →
    (∀ i, lt i J ∈ theory M x → ∃ (p : PTm 2) (z : PTm 1),
      sieveStep M x (C*X) m V (succ (succ (inst2 g i y))) H B
        (inst2 S i y) (inst2 S (succ i) y) r p z ∧
      (lt i N ∈ theory M x → selected M x W i y → fixesAll p r z ∈ theory M x)) →
    gaps (inst2 S zero y) r r Z ∈ theory M x →
    matEq (inst2 S J y) (identityMat r) r r ∈ theory M x →
    le (pw (weight g W N y) r) (coefficient d r Z * L * pw (denominator g N y) r) ∈ theory M x := by
  intro y m V X small fit cap data steps diff last
  have hc := ipra_fact [degree,hd] => le_trans degree hd
  have hm : le one m ∈ theory M x := by
    ipra_derive [degree,size]
    exact Common.one_le_mul _ _ (Common.one_le_mul _ _ (by ipra_le 11) degree) size
  have hv : le one V ∈ theory M x := by
    ipra_derive []
    exact le_trans (by ipra_le 9) (le_add_right (num 10) _)
  obtain ⟨ordinary,damped⟩ := ranked_mass data hc hm hv hz
  refine sieved_weight g W S H B N J (C*X) r d L C Z cut hd degree size rank ?_
    small ?_ cap ordinary damped steps diff last
  · ipra_derive [hc,hz]
    ipra_le sl hc + 2 * 𝔞 C + sl hz
  · intro i hi
    ipra_derive [h := fit i hi]
    exact le_trans (le_succ_self _) h

#print axioms ranked_weight

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
