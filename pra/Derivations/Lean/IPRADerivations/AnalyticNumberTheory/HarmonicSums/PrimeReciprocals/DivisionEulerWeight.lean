import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicDivisionProduct
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.LabeledEulerWeight

/-! # An Euler sieve from a quotient table

The unit has no divisor. Every other occupied row has at least one.
The first divisor is found by the same bounded search for all rows.
No choice of factorizations or stopping stages is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory)
open HarmonicUpper (unitRow)
open HarmonicUpper.Division (stop quotient avoids live_iff multiplication)
open ModelCompleteness (PRAModel)
open RationalPermutationMatrix (fixesAll)
open RationalPermutationSum (permutes)
open WeightedSelection (selected)

structure divisionTable (M : PRAModel) (x : M.V) (g W u : PTm 2) (A B : PTm 3)
    (N J r E K X k : PTm 1) : Prop where
  length : le K E ∈ theory M x
  range : ∀ l j, lt l E ∈ theory M x → lt j r ∈ theory M x →
    lt (inst3 A l j (var 0)) r ∈ theory M x
  unit : lt k K ∈ theory M x
  size : (inst2 u k (var 0) ≐ one) ∈ theory M x
  fixes : ∀ j, lt j r ∈ theory M x → (inst3 A k j (var 0) ≐ j) ∈ theory M x
  indivisible : avoids M x B E k J
  divisor : ∀ l, lt l K ∈ theory M x → (l ≐ k) ∉ theory M x →
    ∃ t, lt t J ∈ theory M x ∧ lt (inst3 B t l (var 0)) E ∈ theory M x
  factors : ∀ t, lt t J ∈ theory M x → ∃ (p back f : PTm 2) (z : PTm 1),
    permutes p back r z ∈ theory M x ∧
    multiplication M x E K r X t (succ (succ (inst2 g t (var 0)))) z u f p A B ∧
    (lt t N ∈ theory M x → selected M x W t (var 0) → fixesAll p r z ∈ theory M x)

variable {M : PRAModel} {x : M.V} {g W u : PTm 2} {A B : PTm 3} {N J r E K X k : PTm 1}

theorem divisionTable.last (h : divisionTable M x g W u A B N J r E K X k) :
    unitRow M x u (stop B E K J) A r E J k := by
  have hk := ipra_fact [a := h.unit,b := h.length] => lt_of_lt_of_le a b
  refine ⟨hk,h.size,?_,h.fixes⟩
  intro l _
  rw [live_iff B E K l (by ipra_derive []; exact le_refl J)]
  constructor
  · rintro ⟨occupied,none⟩
    by_contra ne
    obtain ⟨t,ht,hit⟩ := h.divisor l occupied ne
    exact none t ht hit
  · intro same
    refine ⟨?_,fun t ht hit => h.indivisible t ht ?_⟩
    · exact ipra_fact [same,a := h.unit] => lt_congr same.eqSymm (.eqRefl _) a
    · ipra_derive [hit,same]
      exact lt_congr (congrInst3 B (.eqRefl _) same (.eqRefl _)) (.eqRefl _) hit

theorem divisionTable.action (h : divisionTable M x g W u A B N J r E K X k) :
    labelAction M x g W u (stop B E K J) A N J r E X := by
  refine ⟨h.range,⟨k,h.last⟩,?_⟩
  intro t ht
  obtain ⟨p,back,f,z,perm,product,fixed⟩ := h.factors t ht
  exact ⟨p,back,f,quotient B t,z,perm,product.label ht,fixed⟩

#print axioms divisionTable.last
#print axioms divisionTable.action

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
