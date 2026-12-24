import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.MultiplicationEulerWeight
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.LabelPrefixComparison

/-! # The Euler weight estimate from a multiplication table

The comparison of ordinary column totals concerns only the occupied
prefix. Neither that comparison nor the product data mentions a
division algorithm, the sifted lists or their matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations
open BinaryDamping (sorted)
open GeneratedModels (theory)
open ModelCompleteness (PRAModel)
open NaturalHistogram (count)
open WeightedSelection (weight denominator)

theorem productTable.weight_bound {M : PRAModel} {x : M.V} {g W u : PTm 2} {A F : PTm 3}
    {N J r d L C Z K k : PTm 1} (cut : le N J ∈ theory M x) (hd : le d C ∈ theory M x)
    (degree : le one d ∈ theory M x) (size : le one L ∈ theory M x)
    (rank : le one r ∈ theory M x) (hz : le (num 3*C) Z ∈ theory M x) :
    let y := (var 0 : PTm 1)
    let X := sieveCutoff r d L C Z
    productTable M x g W u A F N J r (C*X) K X k →
    (∀ t, lt t N ∈ theory M x →
      (Primes.prime (succ (succ (inst2 g t y))) ⋏
        le (succ (succ (inst2 g t y))) (pw two L)) ∈ theory M x) →
    (∀ t, lt t J ∈ theory M x → le (succ (succ (inst2 g t y))) X ∈ theory M x) →
    (∀ b, lt b X ∈ theory M x → le (count g J y b) d ∈ theory M x) →
    sorted M x u (C*X) →
    (∀ l, lt l (C*X) ∈ theory M x → le one (inst2 u l y) ∈ theory M x ∧
      lt l (C*inst2 u l y) ∈ theory M x) →
    ordinaryPrefix M x u A r K Z →
    le (pw (weight g W N y) r) (coefficient d r Z * L * pw (denominator g N y) r) ∈ theory M x := by
  intro y X h small fit cap order bounds compare
  have table := h.division (fun l hl => (bounds l hl).1)
  exact labelAction.weight_bound cut hd degree size rank hz table.action
    small fit cap order bounds (compare.comparison _ _ _)

#print axioms productTable.weight_bound

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
