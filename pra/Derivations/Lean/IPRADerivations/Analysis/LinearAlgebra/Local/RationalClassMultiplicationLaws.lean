import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassMultiplication
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelAddressCommutation

/-! # Unit, translation and associativity for computed class multiplication -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1550000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (identityMat)
open RationalStarAlgebraTraceForm (algCoords_regRep)

variable {M : PRAModel} {x : M.V} {E e d D k i j : PTm 1} {A C T m : PTm 1}

theorem IdealProduct.unit (g : IdealProduct M x E d A (identityMat d) C)
    (ord : orderData E e d D ∈ theory M x) (a : fullIdeal E A d ∈ theory M x) :
    (classIndex E e d D C ≐ classIndex E e d D A) ∈ theory M x := by
  have unit : InIdeal M x (identityMat d) d e :=
    ⟨ipra_fact [ord] => ord.andE₂.andE₂.andE₁,ipra_fact [ord] => (order_unit ord).andE₁⟩
  have ca := columns_of_members ord g.full (B := A)
    (fun z => (g.swap ord).into ord a (fun u v => v.left ord a u.integral) z)
  have ac := columns_of_members ord a (B := C) fun {X} z =>
    (g.mul z unit).congr ord g.full z.integral
      (ipra_fact [ord] => algCoords_regRep E e d X ord.andE₁.andE₁.andE₁)
  exact ipra_fact [ord,c := g.full,a,ac,ca] => class_of_columns ord c a ac ca

theorem ClassPresentations.unit (h : ClassPresentations M x E e d D k)
    (ord : orderData E e d D ∈ theory M x) (hi : (classBit E e d D i ≐ one) ∈ theory M x) :
    (classTimes E e d D k i (classIndex E e d D (identityMat d)) ≐ i) ∈ theory M x := by
  have a := ipra_fact [ord,hi] => (class_entry ord hi).andE₂.andE₁
  have o := ipra_fact [ord] => order_ideal ord
  have prod := (h.read hi).product ord o (h.modulus.contains hi)
  ipra_derive [ord,o,hi,iy := (h.read hi).integral.2,hk := h.modulus.positive,eq := prod.unit ord a]
  exact ipra_chain Prf.eqTrans [kernel_on_class ord o iy hk,eq,(classBit_spec hi).andE₂]

private theorem address_congr {n : ℕ} {Γ : List (Fm PTm n)}
    (E e d D T m : PTm n) {i j : PTm n} (eq : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] kernelAddress E e d D T m i ≐ kernelAddress E e d D T m j := by
  ipra_rw [eq] using [subst_kernelAddress]

theorem ClassPresentations.shift (h : ClassPresentations M x E e d D k)
    (ord : orderData E e d D ∈ theory M x) (hi : (classBit E e d D i ≐ one) ∈ theory M x)
    (hj : (classBit E e d D j ≐ one) ∈ theory M x) (it : integerRect T d one ∈ theory M x)
    (hm : le one m ∈ theory M x) :
    (classTimes E e d D k (kernelAddress E e d D T m i) j ≐
      kernelAddress E e d D T m (classTimes E e d D k i j)) ∈ theory M x := by
  have on := ipra_fact [ord,it,hm,hi] => (kernel_address ord it hm hi).andE₂.andE₁
  have eq := kernel_address_comm ord (h.read hj).integral.2 h.modulus.positive it hm hi
  ipra_derive [eq,f := h.comm ord on hj,g := h.comm ord hi hj]
  exact (f.eqTrans eq).eqTrans (address_congr E e d D T m g.eqSymm)

theorem ClassPresentations.assoc (h : ClassPresentations M x E e d D k)
    (ord : orderData E e d D ∈ theory M x) (hi : (classBit E e d D i ≐ one) ∈ theory M x)
    (hj : (classBit E e d D j ≐ one) ∈ theory M x) {l : PTm 1} (hl : (classBit E e d D l ≐ one) ∈ theory M x) :
    (classTimes E e d D k (classTimes E e d D k i j) l ≐
      classTimes E e d D k i (classTimes E e d D k j l)) ∈ theory M x :=
  h.shift ord hj hl (h.read hi).integral.2 h.modulus.positive

#print axioms IdealProduct.unit
#print axioms ClassPresentations.unit
#print axioms ClassPresentations.shift
#print axioms ClassPresentations.assoc

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
