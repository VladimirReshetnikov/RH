import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicTableProgram
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.MaskedEulerWeight

/-! # An Euler weight bound from one arithmetic selection test

All matrix codes and all entry sums are constructed from the sizes and
the selection test. Only the ordinary reciprocal sums at stage zero
enter the discrepancy hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations
open BinaryDamping (ordinary weights sorted)
open DeterminantErrorSchedule (exponent)
open GaussianCharacteristicSensitivity (sensitivity)
open GaussianEuclideanDistanceName (fraction)
open GeneratedModels (theory)
open HarmonicUpper (tableTest lastMask matched)
open ModelCompleteness (PRAModel)
open NaturalHistogram (count)
open RationalFiniteSum (sum)
open RationalPermutationMatrix (fixesAll)
open RationalPermutationSum (permutes)
open RationalSumTable (matrices masked terms)
open RationalTwoSidedGap (gap)
open WeightedSelection (selected weight denominator)

def prefixComparison (M : PRAModel) (x : M.V) (u test : PTm 2) (r E Z : PTm 1) : Prop :=
  let R := terms (masked test (ordinary u)) zero
  ∀ i j k, lt i r ∈ theory M x → lt j r ∈ theory M x → le k E ∈ theory M x →
    gap (sum (R i j) k (var 0)) (sum (R i zero) k (var 0)) (fraction Z one) ∈ theory M x

def sieveCutoff (r d L C Z : PTm 1) :=
  let m := num 12*d*L
  pw two (m*exponent (pw two (d*r)) (sensitivity r (m*Z)) C m)

structure sieveProgram (M : PRAModel) (x : M.V) (g W u test : PTm 2) (N J r d L C Z X : PTm 1)
    (P : PTm 1 → PTm 1 → PTm 1 → PTm 1 → Prop) : Prop where
  small : ∀ i, lt i N ∈ theory M x →
    (Primes.prime (succ (succ (inst2 g i (var 0)))) ⋏
      le (succ (succ (inst2 g i (var 0)))) (pw two L)) ∈ theory M x
  fit : ∀ i, lt i J ∈ theory M x → le (succ (succ (inst2 g i (var 0)))) X ∈ theory M x
  cap : ∀ t, lt t X ∈ theory M x → le (count g J (var 0) t) d ∈ theory M x
  order : sorted M x u (C*X)
  bounds : ∀ l, lt l (C*X) ∈ theory M x → le one (inst2 u l (var 0)) ∈ theory M x ∧
    lt l (C*inst2 u l (var 0)) ∈ theory M x
  selection : tableTest M x test r (C*X) J P
  compare : prefixComparison M x u test r (C*X) Z
  steps : ∀ i, lt i J ∈ theory M x → ∃ (p back f b : PTm 2) (z : PTm 1),
    permutes p back r z ∈ theory M x ∧
    matched M x r (C*X) X (succ (succ (inst2 g i (var 0)))) z u back f b (P i) (P (succ i)) ∧
    (lt i N ∈ theory M x → selected M x W i (var 0) → fixesAll p r z ∈ theory M x)
  last : lastMask M x u r (C*X) (P J)

variable {M : PRAModel} {x : M.V} {g W u test : PTm 2} {N J r d L C Z X : PTm 1}
  {P : PTm 1 → PTm 1 → PTm 1 → PTm 1 → Prop}

theorem sieveProgram.columns (h : sieveProgram M x g W u test N J r d L C Z X P) :
    ordinaryColumns M x u r (C*X) Z (P zero) := by
  have start := h.selection zero (by ipra_derive []; exact zero_le _)
  refine ⟨terms (masked test (ordinary u)) zero,?_⟩
  intro i j hi hj
  exact ⟨fun l hl => (start i j l hi hj hl).pick_term _,
    fun k hk => h.compare i j k hi hj hk⟩

theorem sieveProgram.weight_bound
    (h : sieveProgram M x g W u test N J r d L C Z (sieveCutoff r d L C Z) P)
    (cut : le N J ∈ theory M x) (hd : le d C ∈ theory M x)
    (degree : le one d ∈ theory M x) (size : le one L ∈ theory M x)
    (rank : le one r ∈ theory M x) (hz : le (num 3*C) Z ∈ theory M x) :
    le (pw (weight g W N (var 0)) r)
      (coefficient d r Z * L * pw (denominator g N (var 0)) r) ∈ theory M x := by
  let m := num 12*d*L
  let V := exponent (pw two (d*r)) (sensitivity r (m*Z)) C m
  let B := masked test (weights m V u)
  let S := matrices B (C*sieveCutoff r d L C Z) r r
  exact masked_weight g W S u N J r d L C Z cut hd degree size rank hz h.small h.fit h.cap
    h.order h.bounds (terms B) P (fun _ ht => h.selection.cells u m V ht) h.columns h.steps
    (h.selection.terminal m V h.last)

#print axioms sieveProgram.columns
#print axioms sieveProgram.weight_bound

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
