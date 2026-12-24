import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicMultiplicationTable
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.DivisionEulerWeight

/-! # A sieve from multiplication alone

Every occupied nonunit row must occur as a product. Positivity of
the sizes excludes the unit from each image. Bounded search gives
the entire quotient table, including the missing entries. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory)
open GeneratedModels.FirstPreimage (inverse inverse_lt_iff)
open HarmonicUpper.Division (productStep multiple)
open ModelCompleteness (PRAModel)
open RationalPermutationMatrix (fixesAll)
open RationalPermutationSum (permutes)
open WeightedSelection (selected)

structure productTable (M : PRAModel) (x : M.V) (g W u : PTm 2) (A F : PTm 3)
    (N J r E K X k : PTm 1) : Prop where
  length : le K E ∈ theory M x
  range : ∀ l j, lt l E ∈ theory M x → lt j r ∈ theory M x →
    lt (inst3 A l j (var 0)) r ∈ theory M x
  unit : lt k K ∈ theory M x
  size : (inst2 u k (var 0) ≐ one) ∈ theory M x
  fixes : ∀ j, lt j r ∈ theory M x → (inst3 A k j (var 0) ≐ j) ∈ theory M x
  coverage : ∀ l, lt l K ∈ theory M x → (l ≐ k) ∉ theory M x →
    ∃ t, lt t J ∈ theory M x ∧ multiple M x F E t l
  factors : ∀ t, lt t J ∈ theory M x → ∃ (p back : PTm 2) (z : PTm 1),
    permutes p back r z ∈ theory M x ∧
    productStep M x E K r X t (succ (succ (inst2 g t (var 0)))) z u p A F ∧
    (lt t N ∈ theory M x → selected M x W t (var 0) → fixesAll p r z ∈ theory M x)

theorem productTable.division {M : PRAModel} {x : M.V} {g W u : PTm 2} {A F : PTm 3}
    {N J r E K X k : PTm 1} (h : productTable M x g W u A F N J r E K X k)
    (pos : ∀ l, lt l E ∈ theory M x → le one (inst2 u l (var 0)) ∈ theory M x) :
    divisionTable M x g W u A (inverse F E) N J r E K X k := by
  refine ⟨h.length,h.range,h.unit,h.size,h.fixes,?_,?_,?_⟩
  · intro t ht
    obtain ⟨_,_,_,_,step,_⟩ := h.factors t ht
    have hk := ipra_fact [a := h.unit,b := h.length] => lt_of_lt_of_le a b
    rw [inverse_lt_iff]
    exact step.no_unit hk h.size (by ipra_derive []; exact Order.lt_succ_of_le (Common.one_le_succ _)) pos
  · intro l occupied ne
    obtain ⟨t,ht,hit⟩ := h.coverage l occupied ne
    exact ⟨t,ht,(inverse_lt_iff _ _ _ _).mpr hit⟩
  · intro t ht
    obtain ⟨p,back,z,perm,step,fixed⟩ := h.factors t ht
    exact ⟨p,back,_,z,perm,step.division,fixed⟩

#print axioms productTable.division

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
