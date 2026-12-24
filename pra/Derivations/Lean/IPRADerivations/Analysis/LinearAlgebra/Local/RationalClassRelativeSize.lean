import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassMultiplication
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPresentationCofactor
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitResidueNorm

/-! # Two computable class invariants with product a norm coprime to the modulus -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1450000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalIntegralBlocks (integerRect)

def classCofactor {n : ℕ} (E e d D k i : PTm n) :=
  let A := classBasis d D i
  sizeCofactor E d k (presentationX E e d A k) (presentationY E e d A k)

def classRelativeSize {n : ℕ} (E e d D k i : PTm n) :=
  let A := classBasis d D i
  relativeSize E A d (presentationX E e d A k)

ipra_subst classCofactor [subst_sizeCofactor,subst_presentationX,subst_presentationY,subst_classBasis]
ipra_subst classRelativeSize [subst_relativeSize,subst_presentationX,subst_classBasis]

def ElementNorm (M : PRAModel) (x : M.V) (E d t : PTm 1) : Prop :=
  ∃ Z, integerRect Z d one ∈ theory M x ∧ (t ≐ norm E d Z) ∈ theory M x

variable {M : PRAModel} {x : M.V} {E e d D k i j : PTm 1} {r : PTm 1}

theorem ClassPresentations.norm_pair (h : ClassPresentations M x E e d D k)
    (ord : orderData E e d D ∈ theory M x) (hi : (classBit E e d D i ≐ one) ∈ theory M x) :
    let c := classCofactor E e d D k i
    let s := classRelativeSize E e d D k i
    ElementNorm M x E d (c*s) ∧ (gcd k (c*s) ≐ one) ∈ theory M x := by
  have a := ipra_fact [ord,hi] => (class_entry ord hi).andE₂.andE₁
  have u := h.read hi
  have idx := u.index ord a (h.modulus.contains hi)
  obtain ⟨G,_,res⟩ := u.residue
  have hk := h.modulus.positive
  have eq := ipra_fact [ord,a,hk,idx,res,mx := u.member] => cofactor_generator ord a hk idx res mx
  refine ⟨⟨G,ipra_fact [res] => res.andE₂.andE₂.andE₁,eq⟩,?_⟩
  ipra_derive [ord,hk,res,eq]
  unfold productResidue at res
  ipra_rcases res as ⟨_,_,ig,iw,_,err⟩
  have cop := norm_coprime_power one ord.andE₁.andE₁.andE₁ ord.andE₂.andE₁
    ord.andE₂.andE₂.andE₁ hk ig iw err
  exact (Gcd.congrGcd (Common.pw_one k).eqSymm eq).eqTrans cop

theorem ClassPresentations.coprime (h : ClassPresentations M x E e d D k)
    (ord : orderData E e d D ∈ theory M x) (hi : (classBit E e d D i ≐ one) ∈ theory M x)
    (hr : dvd r k ∈ theory M x) :
    (gcd r (classCofactor E e d D k i) ≐ one) ∈ theory M x ∧
    (gcd r (classRelativeSize E e d D k i) ≐ one) ∈ theory M x := by
  have cop := (h.norm_pair ord hi).2
  constructor
  · exact ipra_fact [cop,hr] => Gcd.coprime_divisors cop hr (dvd_of_multiple (.eqRefl _))
  · exact ipra_fact [cop,hr] => Gcd.coprime_divisors cop hr (dvd_of_multiple (mul_comm _ _))

#print axioms subst_classCofactor
#print axioms subst_classRelativeSize

#print axioms ClassPresentations.norm_pair
#print axioms ClassPresentations.coprime

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
