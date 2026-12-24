import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelSeed

/-! # The partner program for a prime kernel

The basis search, computation of the quotient and patching of the
partner all use the same order and modulus. Only the multiplier
has to be supplied by the factor list. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

def kernelPartner {n : ℕ} (E e d T p : PTm n) :=
  patchedPartner E e d p (kernelSeed E d T p) (seedValue E d T p)

ipra_subst kernelPartner [subst_patchedPartner,subst_kernelSeed,subst_seedValue]

variable {M : PRAModel} {x : M.V} {E e d D p T : PTm 1}

theorem PrimeKernel.partner_spec (k : PrimeKernel M x E d p T)
    (ord : orderData E e d D ∈ theory M x) (hp : le one p ∈ theory M x)
    (h : MaximalAt M x E d p) :
    ∃ R H I J L, kernelPair E e d T (kernelPartner E e d T p) R p H I J L ∈ theory M x := by
  obtain ⟨is',ir,ts,out⟩ := k.seed ord hp h
  exact k.pair ord hp is' ir ts out

#print axioms subst_kernelPartner
#print axioms PrimeKernel.partner_spec

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
