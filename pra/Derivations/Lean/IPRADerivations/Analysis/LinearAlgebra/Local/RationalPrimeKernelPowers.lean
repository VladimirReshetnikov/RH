import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPowerSteps
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeKernelWitness
import IPRADerivations.Foundations.GeneratedModels.BoundedTermInduction

/-! # Powers outside a prime kernel

Induct on the test that the power lies outside the lattice. The base
case uses properness and the step cancels a factor of R. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_neg_iff)
open RationalCosetCode (latticeMem latticeMem_congr subst_latticeMem)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (identityMat)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_induction BoundedTest)

variable {M : PRAModel} {x : M.V} {E e d D p T R : PTm 1}

theorem PrimeKernel.power_out (k : PrimeKernel M x E d p T)
    (ord : orderData E e d D ∈ theory M x) (hp : le one p ∈ theory M x)
    (ir : integerRect R d one ∈ theory M x)
    (out : latticeMem (idealKernel E (identityMat d) d T p) d R ∉ theory M x)
    (N : PTm 1) :
    latticeMem (idealKernel E (identityMat d) d T p) d (powerValue E e d R N) ∉ theory M x := by
  let A := idealKernel E (identityMat d) d T p
  let φ := neg (latticeMem (Syn.shift A) (Syn.shift d)
    (powerValue (Syn.shift E) (Syn.shift e) (Syn.shift d) (Syn.shift R) (var 0)))
  have a := ipra_fact [ord,t := k.integral,hp] => kernel_full ord (order_ideal ord) t hp
  have i (j) := ipra_fact [ord,ir] =>
    integer_powerValue j ord.andE₂.andE₁ ord.andE₂.andE₂.andE₁ ir
  refine bounded_induction (M := M) (x := x)
    (P := fun j => latticeMem A d (powerValue E e d R j) ∉ theory M x)
    N (BoundedTest.qf (φ := φ) ⟨trivial,trivial⟩) ?_ ?_ ?_
  · intro j
    rw [← mem_neg_iff]
    simp only [φ,subst_neg,subst_latticeMem,subst_powerValue,Syn.subst_var,Syn.inst_zero,
      Syn.subst_inst_shift]
  · intro hit
    apply k.proper ord hp
    ipra_derive [ord,a,i0 := i zero,hit]
    exact latticeMem_congr a.andE₁ a.andE₂.andE₁ ord.andE₂.andE₂.andE₂.andE₂
      i0 ord.andE₂.andE₂.andE₁ (powerValue_zero E e d R) hit
  · intro j _ hj hit
    apply hj
    refine k.cancel _ _ ir (i j) out ?_
    ipra_derive [ord,a,ir,ij := i j,is' := i (succ j),hit]
    exact latticeMem_congr a.andE₁ a.andE₂.andE₁ ord.andE₂.andE₂.andE₂.andE₂
      is' (integer_product ord.andE₂.andE₁ ir ij) (powerValue_succ E e d R j) hit

#print axioms PrimeKernel.power_out

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
