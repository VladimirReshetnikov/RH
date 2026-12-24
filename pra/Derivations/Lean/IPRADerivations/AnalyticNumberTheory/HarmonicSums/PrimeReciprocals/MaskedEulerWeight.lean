import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicMatchedStep
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.AbelEulerWeight

/-! # An Euler weight bound from a sorted list with matched selections

Sizes determine both weights. The initial masks also select the ordinary
harmonic sums used to bound column differences. Later masks need only
respect the matching for the prime removed at that step. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations
open BinaryDamping (ordinary weights sorted table_rank table_restricted)
open DeterminantErrorSchedule (exponent)
open GaussianCharacteristicSensitivity (sensitivity)
open GaussianEuclideanDistanceName (fraction)
open GeneratedModels (theory)
open HarmonicUpper (maskedCells matched)
open ModelCompleteness (PRAModel)
open NaturalHistogram (count)
open RationalFiniteSum (sum)
open RationalMask (pick)
open RationalMatrixAlgebra (identityMat matEq)
open RationalPermutationMatrix (fixesAll)
open RationalPermutationSum (permutes)
open RationalTwoSidedGap (gap)
open WeightedSelection (selected weight denominator)

variable {M : PRAModel} {x : M.V}

def ordinaryColumns (M : PRAModel) (x : M.V) (u : PTm 2) (r E Z : PTm 1)
    (P : PTm 1 → PTm 1 → PTm 1 → Prop) : Prop :=
  let y := (var 0 : PTm 1)
  ∃ R : PTm 1 → PTm 1 → PTm 2, ∀ i j, lt i r ∈ theory M x → lt j r ∈ theory M x →
    (∀ l, lt l E ∈ theory M x →
      pick M x (P i j l) (inst2 (R i j) l y) (inst2 (ordinary u) l y)) ∧
    ∀ k, le k E ∈ theory M x →
      gap (sum (R i j) k y) (sum (R i zero) k y) (fraction Z one) ∈ theory M x

theorem ordinaryColumns.harmonic {u : PTm 2} {r E Z S m V : PTm 1}
    {P : PTm 1 → PTm 1 → PTm 1 → Prop} {F : PTm 1 → PTm 1 → PTm 2}
    (data : ordinaryColumns M x u r E Z P)
    (size : ∀ l, lt l E ∈ theory M x → le one (inst2 u l (var 0)) ∈ theory M x)
    (cells : maskedCells M x S r E m V u F P) :
    harmonicColumns M x S r Z m (pw two V) E u := by
  obtain ⟨R,ordinary⟩ := data
  intro i j hi hj
  have same (b) (hb : lt b r ∈ theory M x) :=
    table_restricted (P := R i b) (A := F i b) (sel := P i b) (m := m) (V := V) size
      fun l hl => ⟨(ordinary i b hi hb).1 l hl,(cells i b hi hb).2 l hl⟩
  have h₀ := ipra_fact [hj] => lt_of_le_of_lt (zero_le j) hj
  exact ⟨R i j,R i zero,F i j,F i zero,same j hj,same zero h₀,
    (cells i j hi hj).1,(cells i zero hi h₀).1,(ordinary i j hi hj).2⟩

theorem masked_weight (g W S u : PTm 2) (N J r d L C Z : PTm 1)
    (cut : le N J ∈ theory M x) (hd : le d C ∈ theory M x)
    (degree : le one d ∈ theory M x) (size : le one L ∈ theory M x)
    (rank : le one r ∈ theory M x) (hz : le (num 3*C) Z ∈ theory M x) :
    let y := (var 0 : PTm 1)
    let m := num 12*d*L
    let V := exponent (pw two (d*r)) (sensitivity r (m*Z)) C m
    let X := pw two (m*V)
    let E := C*X
    (∀ i, lt i N ∈ theory M x →
      (Primes.prime (succ (succ (inst2 g i y))) ⋏
        le (succ (succ (inst2 g i y))) (pw two L)) ∈ theory M x) →
    (∀ i, lt i J ∈ theory M x → le (succ (succ (inst2 g i y))) X ∈ theory M x) →
    (∀ t, lt t X ∈ theory M x → le (count g J y t) d ∈ theory M x) →
    sorted M x u E →
    (∀ l, lt l E ∈ theory M x → le one (inst2 u l y) ∈ theory M x ∧
      lt l (C*inst2 u l y) ∈ theory M x) →
    ∀ (F : PTm 1 → PTm 1 → PTm 1 → PTm 2) (P : PTm 1 → PTm 1 → PTm 1 → PTm 1 → Prop),
    (∀ i, le i J ∈ theory M x → maskedCells M x (inst2 S i y) r E m V u (F i) (P i)) →
    ordinaryColumns M x u r E Z (P zero) →
    (∀ i, lt i J ∈ theory M x → ∃ (p back f b : PTm 2) (z : PTm 1),
      permutes p back r z ∈ theory M x ∧
      matched M x r E X (succ (succ (inst2 g i y))) z u back f b (P i) (P (succ i)) ∧
      (lt i N ∈ theory M x → selected M x W i y → fixesAll p r z ∈ theory M x)) →
    matEq (inst2 S J y) (identityMat r) r r ∈ theory M x →
    le (pw (weight g W N y) r) (coefficient d r Z * L * pw (denominator g N y) r) ∈ theory M x := by
  intro y m V X E small fit cap order bounds F P cells columns steps last
  have pos (l) (hl : lt l E ∈ theory M x) := (bounds l hl).1
  have start := cells zero (by ipra_derive []; exact zero_le _)
  refine ranked_weight g W S (ordinary u) (weights m V u) N J r d L C Z cut hd degree size rank hz
    small fit cap (table_rank m V bounds) ?_ ((columns.harmonic pos start).gaps order) last
  intro i hi
  obtain ⟨p,back,f,b,z,perm,h,fixed⟩ := steps i hi
  exact ⟨p,z,h.step perm pos (cells i (ipra_fact [hi] => le_of_lt hi)) (cells (succ i) hi),fixed⟩

#print axioms ordinaryColumns.harmonic
#print axioms masked_weight

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
