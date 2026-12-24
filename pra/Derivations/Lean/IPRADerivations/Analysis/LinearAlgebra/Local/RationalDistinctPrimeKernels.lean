import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCoprimeSeparation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeKernelSeparation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeKernelCongruence

/-! # Separating a new prime kernel from a previous one

A list may reject a proposed entry if its kernel is contained in
a previous kernel over the same prime. Every retained entry then
admits the separation certificates for the earlier entries. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_neg_iff)

variable {M : PRAModel} {x : M.V} {E e d D p q T V : PTm 1}

theorem PrimeKernel.distinct (a : PrimeKernel M x E d p T) (b : PrimeKernel M x E d q V)
    (ord : orderData E e d D ∈ theory M x)
    (hp : prime p ∈ theory M x) (hq : prime q ∈ theory M x)
    (fresh : (p ≐ q) ∈ theory M x → ¬ KernelLE M x E d p T V) :
    ∃ U W F G, separates E e d T p V q U W F G ∈ theory M x := by
  by_cases eq : (p ≐ q) ∈ theory M x
  · have bp := b.change_modulus (ipra_fact [eq] => eq.eqSymm)
    have pos := ipra_fact [hp] => le_of_lt hp.andE₁
    by_contra none
    apply fresh eq
    intro X ix hit
    by_contra out
    obtain ⟨U,W,F,G,sep⟩ := bp.separate a ord pos ix hit out
    refine none ⟨W,U,G,F,?_⟩
    ipra_derive [eq,sep]
    ipra_rw [← eq] using [subst_separates]
    exact separates_symm sep
  · have sep := ipra_fact [ord,it := a.integral,iv := b.integral,hp,hq,ne := mem_neg_iff.mpr eq] =>
      prime_separation ord it iv hp hq ne
    exact ⟨_,_,_,_,sep⟩

#print axioms PrimeKernel.distinct

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
