import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTableModel
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableCoverage

/-! # Strict descent through a covering list of factors

A factor of degree at least two strictly increases the positive
size of an occupied row. Since the table is sorted, each nonunit
row has a preimage at an earlier position. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {b : ClassTable} {M : PRAModel} {x : M.V} {J t s l : PTm 1}

theorem Valid.mul_strict (h : b.Valid M x J) (ht : lt t J ∈ theory M x)
    (large : le two (b.degree t) ∈ theory M x)
    (inside : lt (b.mul t s) b.limit ∈ theory M x) :
    lt s (b.mul t s) ∈ theory M x := by
  ipra_derive [hs := (h.occupied ht inside).1,eq := h.size ht inside,large]
  have pos := le_congr (.eqRefl one) (padded_active hs).eqSymm (index_size_bounds hs).andE₁
  have grow := lt_congr (one_mul _) eq.eqSymm (Order.mul_lt_mul_right (a := one) pos large)
  ipra_rcases lt_or_le s (b.mul t s) as before | after with [grow]
  · exact before
  · exact le_lt_absurd _ (padded_mono b.E b.e b.d b.D b.v after) grow

theorem Valid.predecessor (h : b.Valid M x J) (cover : b.Covers M x J)
    (large : ∀ {t}, lt t J ∈ theory M x → le two (b.degree t) ∈ theory M x)
    (hl : lt l b.count ∈ theory M x) (ne : (l ≐ zero) ∉ theory M x) :
    ∃ t s, lt t J ∈ theory M x ∧ lt s l ∈ theory M x ∧ (b.mul t s ≐ l) ∈ theory M x := by
  obtain ⟨t,ht,s,_,eq⟩ := h.coverage cover hl ne
  rw [tableProducts_at] at eq
  have inside : lt (b.mul t s) b.limit ∈ theory M x :=
    ipra_fact [eq,hl,len := h.length] => lt_congr eq.eqSymm (.eqRefl _) (lt_of_lt_of_le hl len)
  refine ⟨t,s,ht,?_,eq⟩
  exact ipra_fact [eq,step := h.mul_strict ht (large ht) inside] => lt_congr (.eqRefl s) eq step

#print axioms Valid.mul_strict
#print axioms Valid.predecessor

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
