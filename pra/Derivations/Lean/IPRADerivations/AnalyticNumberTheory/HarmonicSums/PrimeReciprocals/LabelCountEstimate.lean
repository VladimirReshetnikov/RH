import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.PowerThresholdGap
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.FactoredEulerWeight
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.LabelThresholdComparison

/-! # Bounding the Euler weight using only integer count comparisons

Below the last occupied size, compare the number of entries of size
at most v that carry j to i with the number carrying zero to i.
A power saving in these differences supplies the reciprocal estimate
at every prefix, including prefixes ending inside a tie. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations
open BinaryDamping (sorted indicator powerExcess)
open GeneratedModels (theory)
open ModelCompleteness (PRAModel)
open NaturalHistogram (count)
open RationalFiniteSum (dyadicCost)
open WeightedSelection (weight denominator)

def labelCountBound (M : PRAModel) (x : M.V) (u : PTm 2) (A : PTm 3) (r K H e : PTm 1) : Prop :=
  ∀ i j, lt i r ∈ theory M x → lt j r ∈ theory M x →
    let a := indicator (labelColumn A j) i
    let b := indicator (labelColumn A zero) i
    powerExcess M x u a b K H e ∧ powerExcess M x u b a K H e

variable {M : PRAModel} {x : M.V} {u : PTm 2} {A : PTm 3} {r K C H e : PTm 1}

theorem ordinaryPrefix.of_counts (h : sorted M x u K)
    (size : ∀ l, lt l K ∈ theory M x → le one (inst2 u l (var 0)) ∈ theory M x)
    (rank : ∀ l, lt l K ∈ theory M x → lt l (C * inst2 u l (var 0)) ∈ theory M x)
    (hH : le one H ∈ theory M x) (he : le one e ∈ theory M x)
    (raw : labelCountBound M x u A r K H e) :
    ordinaryPrefix M x u A r K (dyadicCost H e + num 3*C) := by
  refine ordinaryPrefix.of_thresholds (H := dyadicCost H e) h size rank ?_ ?_
  · ipra_derive []
    ipra_le!
  · intro i j hi hj
    obtain ⟨left,right⟩ := raw i j hi hj
    exact left.compare right hH he size

theorem productTable.weight_bound_of_counts {g W : PTm 2} {F : PTm 3}
    {N J d L k : PTm 1} (cut : le N J ∈ theory M x) (hd : le d C ∈ theory M x)
    (degree : le one d ∈ theory M x) (size : le one L ∈ theory M x)
    (rank : le one r ∈ theory M x) (hH : le one H ∈ theory M x) (he : le one e ∈ theory M x) :
    let y := (var 0 : PTm 1)
    let Z := dyadicCost H e + num 3*C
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
    labelCountBound M x u A r K H e →
    le (pw (weight g W N y) r) (coefficient d r Z * L * pw (denominator g N y) r) ∈ theory M x := by
  intro y Z X h small fit cap order bounds raw
  have hz : le (num 3*C) Z ∈ theory M x := by
    ipra_derive []
    exact le_add_left _ _
  have early (l : PTm 1) (hl : lt l K ∈ theory M x) :=
    bounds l (ipra_fact [hl,len := h.length] => lt_of_lt_of_le hl len)
  exact productTable.weight_bound cut hd degree size rank hz h small fit cap order bounds
    (ordinaryPrefix.of_counts (order.restrict h.length) (fun l hl => (early l hl).1)
      (fun l hl => (early l hl).2) hH he raw)

#print axioms ordinaryPrefix.of_counts
#print axioms productTable.weight_bound_of_counts

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
