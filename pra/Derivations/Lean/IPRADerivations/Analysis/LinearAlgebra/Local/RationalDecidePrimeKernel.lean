import IPRADerivations.Analysis.LinearAlgebra.Local.RationalStableKernelBit

/-! # Correctness of the prime kernel decision procedure

A failed degree comparison has a named counterexample. This
lets the finite program decide the cancellation law even at
points of a model with nonstandard bounds. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory mem_iff_iff mem_neg_iff mem_and_iff of_derivation)
open ModelCompleteness (PRAModel)
open RationalIntegralBlocks (integerRect)
open GeneratedModels.TermHull (bounded_iff)

variable {M : PRAModel} {x : M.V} {E e d D p T : PTm 1}

theorem kernelPrimeBit_iff (ord : orderData E e d D ∈ theory M x)
    (hp : le one p ∈ theory M x) (it : integerRect T d one ∈ theory M x) :
    (kernelPrimeBit E d p T ≐ one) ∈ theory M x ↔ PrimeKernel M x E d p T := by
  have test := mem_iff_iff.mp (of_derivation (M := M) (x := x) .nil (kernelPrimeBit_spec E d p T))
  have off := mem_iff_iff.mp (ipra_fact [ord,hp,it] =>
    residueFlag_iff ord.andE₂.andE₂.andE₂.andE₂ hp it)
  rw [test,kernelStable,mem_and_iff,off,mem_neg_iff,bounded_iff M x]
  case q => repeat constructor
  simp only [subst_degreeRow,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
  exact ⟨fun ⟨nz,rows⟩ => (primeKernel_iff_degree ord hp it nz).mpr rows,
    fun k => ⟨k.nonzero,(primeKernel_iff_degree ord hp it k.nonzero).mp k⟩⟩

#print axioms kernelPrimeBit_iff

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
