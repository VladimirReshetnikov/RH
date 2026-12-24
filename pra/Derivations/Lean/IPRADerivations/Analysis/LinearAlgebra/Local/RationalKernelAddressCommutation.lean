import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelAddress
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelInterchange
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealProductClass

/-! # The actions of any two multiplication kernels on ideal classes commute -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1900000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalIntegralBlocks (integerRect)

theorem kernel_on_class {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A T m : PTm n}
    (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (it : Γ ⊢[PRAAx] integerRect T d one)
    (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] kernelAddress E e d D T m (classIndex E e d D A) ≐
      classIndex E e d D (idealKernel E A d T m) := by
  have h := (classIndex_spec ord a).andE₂
  exact (kernel_class ord (fullIdeal_of_entry h.andE₁) a it hm (classIndex_fixed ord a)).andE₁

variable {M : PRAModel} {x : M.V} {E e d D A T S m p j : PTm 1}

theorem kernel_address_comm (ord : orderData E e d D ∈ theory M x)
    (it : integerRect T d one ∈ theory M x) (hm : le one m ∈ theory M x)
    (is' : integerRect S d one ∈ theory M x) (hp : le one p ∈ theory M x)
    (on : (classBit E e d D j ≐ one) ∈ theory M x) :
    (kernelAddress E e d D T m (kernelAddress E e d D S p j) ≐
      kernelAddress E e d D S p (kernelAddress E e d D T m j)) ∈ theory M x := by
  have a := ipra_fact [ord,on] => (class_entry ord on).andE₂.andE₁
  have t := ipra_fact [ord,a,it,hm] => kernel_full ord a it hm
  have s := ipra_fact [ord,a,is',hp] => kernel_full ord a is' hp
  have ts := ipra_fact [ord,s,it,hm] => kernel_full ord s it hm
  have st := ipra_fact [ord,t,is',hp] => kernel_full ord t is' hp
  have f := columns_of_members (B := idealKernel E (idealKernel E (classBasis d D j) d T m) d S p)
    ord ts (fun z => ⟨z.integral,ipra_fact [ord,a,it,hm,is',hp,iz := z.integral,mz := z.member] =>
      kernel_interchange ord a it hm is' hp iz mz⟩)
  have g := columns_of_members (B := idealKernel E (idealKernel E (classBasis d D j) d S p) d T m)
    ord st (fun z => ⟨z.integral,ipra_fact [ord,a,is',hp,it,hm,iz := z.integral,mz := z.member] =>
      kernel_interchange ord a is' hp it hm iz mz⟩)
  ipra_derive [ord,it,hm,is',hp,t,s,ts,st,f,g]
  exact ipra_chain Prf.eqTrans [kernel_on_class ord s it hm, class_of_columns ord ts st g f,
    (kernel_on_class ord t is' hp).eqSymm]

#print axioms kernel_on_class
#print axioms kernel_address_comm

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
