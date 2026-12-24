import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRetainedKernels

/-! # Coverage survives removal of redundant prime kernels

A witness among the raw addresses supplies a retained kernel
containing it. The prime at the retained address may have a
different expression from the input prime. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.GeneratedModels

def CandidateCover (b : ClassTable) (M : PRAModel) (x : M.V) (f : PTm 2) (N : PTm 1) : Prop :=
  ∀ p T, prime p ∈ theory M x → le p b.v ∈ theory M x → PrimeKernel M x b.E b.d p T →
    ∃ i, lt i N ∈ theory M x ∧ active M x f i ∧ (b.modulus i ≐ p) ∈ theory M x ∧
      KernelLE M x b.E b.d p T (b.left i)

variable {b : ClassTable} {M : PRAModel} {x : M.V} {f : PTm 2} {N i j : PTm 1}

theorem Candidates.cover (h : b.Candidates M x f N) (c : b.CandidateCover M x f N)
    (p T : PTm 1) (hp : prime p ∈ theory M x) (high : le p b.v ∈ theory M x)
    (k : PrimeKernel M x b.E b.d p T) :
    ∃ t, lt t (b.keptCount f N) ∈ theory M x ∧ ((b.retained f N).modulus t ≐ p) ∈ theory M x ∧
      KernelLE M x b.E b.d p T ((b.retained f N).left t) := by
  obtain ⟨i,hi,ai,eq,inc⟩ := c p T hp high k
  obtain ⟨t,ht,hit⟩ := h.laws.covers hi hi (h.self hi ai)
  obtain ⟨_,_,same,sub⟩ := (h.matches_iff (h.kept ht).1 hi).mp hit
  refine ⟨t,ht,?_⟩
  rw [(retained_at b f N t).1,(retained_at b f N t).2]
  exact ⟨ipra_fact [same,eq] => same.eqSymm.eqTrans eq,
    fun X ix hx => sub.change_modulus eq X ix (inc X ix hx)⟩

#print axioms Candidates.cover

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
