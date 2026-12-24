import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassPresentationKernel
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPresentationProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealProductClass

/-! # Computing a symmetric multiplication on active class addresses -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1250000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

def classTimes {n : ℕ} (E e d D k i j : PTm n) :=
  kernelAddress E e d D (presentationY E e d (classBasis d D i) k) k j

ipra_subst classTimes [subst_kernelAddress,subst_presentationY,subst_classBasis]

variable {M : PRAModel} {x : M.V} {E e d D k i j : PTm 1}

theorem ClassPresentations.product (h : ClassPresentations M x E e d D k)
    (ord : orderData E e d D ∈ theory M x) (hi : (classBit E e d D i ≐ one) ∈ theory M x)
    (hj : (classBit E e d D j ≐ one) ∈ theory M x) :
    let A := classBasis d D i
    let B := classBasis d D j
    IdealProduct M x E d A B (idealKernel E B d (presentationY E e d A k) k) :=
  (h.read hi).product ord (ipra_fact [ord,hj] => (class_entry ord hj).andE₂.andE₁)
    (h.modulus.contains hi)

theorem ClassPresentations.active (h : ClassPresentations M x E e d D k)
    (ord : orderData E e d D ∈ theory M x) (hi : (classBit E e d D i ≐ one) ∈ theory M x)
    (hj : (classBit E e d D j ≐ one) ∈ theory M x) :
    (classBit E e d D (classTimes E e d D k i j) ≐ one) ∈ theory M x :=
  ipra_fact [ord,a := (h.product ord hi hj).full] => (class_list ord a).andE₂.andE₁

theorem ClassPresentations.comm (h : ClassPresentations M x E e d D k)
    (ord : orderData E e d D ∈ theory M x) (hi : (classBit E e d D i ≐ one) ∈ theory M x)
    (hj : (classBit E e d D j ≐ one) ∈ theory M x) :
    (classTimes E e d D k i j ≐ classTimes E e d D k j i) ∈ theory M x :=
  (h.product ord hi hj).class_eq ord ((h.product ord hj hi).swap ord)

#print axioms subst_classTimes

#print axioms ClassPresentations.product
#print axioms ClassPresentations.active
#print axioms ClassPresentations.comm

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
