import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassResidueTag
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelAddressCommutation

/-! # The residue tag of a class with a coprime representative index -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCosetCode (weight_id)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (identityMat)

variable {M : PRAModel} {x : M.V} {E e d D k r i j : PTm 1} {F : PTm 2} {A T m : PTm 1}

theorem NormTag.index (t : NormTag M x E d r F) (h : ClassPresentations M x E e d D k)
    (ord : orderData E e d D ∈ theory M x) (hr : dvd r k ∈ theory M x)
    (a : fullIdeal E A d ∈ theory M x) (cop : (gcd r (weight A d) ≐ one) ∈ theory M x) :
    (inst2 (classResidueTag E e d D k F) (classIndex E e d D A) (var 0) ≐
      inst2 F (weight A d) (var 0)) ∈ theory M x := by
  rw [classResidueTag_at]
  have on := ipra_fact [ord,a] => (class_list ord a).andE₂.andE₁
  obtain ⟨c,s⟩ := h.coprime ord on hr
  exact t.compare c cop s (h.norm_pair ord on).1 (h.norm_index ord a)

theorem NormTag.kernel (t : NormTag M x E d r F) (h : ClassPresentations M x E e d D k)
    (ord : orderData E e d D ∈ theory M x) (hr : dvd r k ∈ theory M x)
    (it : integerRect T d one ∈ theory M x) (hm : le one m ∈ theory M x)
    (cop : (gcd r (kernelDegree E (identityMat d) d T m) ≐ one) ∈ theory M x) :
    let O := identityMat d
    let j := kernelAddress E e d D T m (classIndex E e d D O)
    (inst2 (classResidueTag E e d D k F) j (var 0) ≐
      inst2 F (kernelDegree E O d T m) (var 0)) ∈ theory M x := by
  have o := ipra_fact [ord] => order_ideal ord
  have a := ipra_fact [ord,o,it,hm] => kernel_full ord o it hm
  have w := ipra_fact [ord,o,it,hm] =>
    (kernel_volume ord o it hm).eqSymm.eqTrans ((congrMul (weight_id d) (.eqRefl _)).eqTrans (one_mul _))
  have ca := ipra_fact [cop,w] => (Gcd.congrGcd (.eqRefl r) w).eqTrans cop
  ipra_derive [ord,o,it,hm,w,f := t.index h ord hr a ca]
  exact ipra_chain [congrInst2 (classResidueTag E e d D k F) (kernel_on_class ord o it hm)
    (.eqRefl _),f,congrInst2 F w (.eqRefl _)]

#print axioms NormTag.index
#print axioms NormTag.kernel

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
