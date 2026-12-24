import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNormTags
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNormImageLabel
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelPresentationIndex
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassTagTranslation

/-! # Testing the joint label of a paired kernel on the order -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1750000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalMatrixAlgebra (identityMat)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {ν : PTm 2} {n : PTm 1} {k r i j B J : PTm 1}
open RationalIntegralAdjugate (weight)
open RationalCosetCode (latticeMem)

variable {F : PTm 2} {m T S R H I U L : PTm 1}

theorem RelativeNorm.kernel_tag (h : RelativeNorm M x p q ν n)
    (dim : (p.d ≐ n * q.d) ∈ theory M x) (c : ClassPresentations M x p.E p.e p.d p.D k)
    (pair : kernelPair p.E p.e p.d T S R m H I U L ∈ theory M x)
    (j : fullIdeal q.E J q.d ∈ theory M x)
    (test : ∀ {V}, InIdeal M x (idealKernel p.E (identityMat p.d) p.d T m) p.d V →
      latticeMem J q.d (inst2 ν V (var 0)) ∈ theory M x)
    (size : (weight J q.d ≐ kernelDegree p.E (identityMat p.d) p.d T m) ∈ theory M x) :
    let i := kernelAddress p.E p.e p.d p.D T m (classIndex p.E p.e p.d p.D (identityMat p.d))
    (inst2 (normReader p q ν n k) i (var 0) ≐ classIndex q.E q.e q.d q.D J) ∈ theory M x := by
  have ord := h.source
  have o := h.order.source
  have it := ipra_fact [pair] => pair.andE₁
  have hm := ipra_fact [pair] => pair.andE₂.andE₂.andE₂.andE₁
  have a := ipra_fact [ord,o,it,hm] => kernel_full ord o it hm
  have w := ipra_fact [ord,it,hm,size] => size.eqTrans (order_kernel_weight ord it hm).eqSymm
  obtain ⟨mem,_,_,pres⟩ := paired_presentation ord pair
  have eq := h.label dim c a j pres mem test w
  rw [← normReader_at] at eq
  ipra_derive [ord,o,it,hm,eq]
  exact (congrInst2 (normReader p q ν n k) (kernel_on_class ord o it hm) (.eqRefl _)).eqTrans eq

theorem RelativeNorm.kernel_zero (h : RelativeNorm M x p q ν n)
    (t : NormTag M x p.E p.d r F) (c : ClassPresentations M x p.E p.e p.d p.D k)
    (hr : dvd r k ∈ theory M x)
    (dim : (p.d ≐ n * q.d) ∈ theory M x)
    (pair : kernelPair p.E p.e p.d T S R m H I U L ∈ theory M x)
    (j : fullIdeal q.E J q.d ∈ theory M x)
    (test : ∀ {V}, InIdeal M x (idealKernel p.E (identityMat p.d) p.d T m) p.d V →
      latticeMem J q.d (inst2 ν V (var 0)) ∈ theory M x)
    (size : (weight J q.d ≐ kernelDegree p.E (identityMat p.d) p.d T m) ∈ theory M x)
    (cop : (gcd r (kernelDegree p.E (identityMat p.d) p.d T m) ≐ one) ∈ theory M x)
    (value : (inst2 F (kernelDegree p.E (identityMat p.d) p.d T m) (var 0) ≐ inst2 F one (var 0)) ∈ theory M x)
    (unit : (classIndex q.E q.e q.d q.D J ≐ classIndex q.E q.e q.d q.D (identityMat q.d)) ∈ theory M x) :
    let b := p.normTags q F ν n k
    (b.label (b.shifted T m b.principal) ≐ zero) ∈ theory M x := by
  intro b
  have ord : orderData b.E b.e b.d b.D ∈ theory M x := h.source
  have live := ClassImage.principal_live (b := b) ord
  have hit := ClassImage.shifted_live ord pair live
  obtain ⟨u,v⟩ := h.unit_tags t c hr
  have l := t.kernel c h.source hr (ipra_fact [pair] => pair.andE₁)
    (ipra_fact [pair] => pair.andE₂.andE₂.andE₂.andE₁) cop
  have g := h.kernel_tag dim c pair j test size
  have same := (ClassImage.equal_tags ord hit live).mpr
    ⟨ipra_fact [l,value,u] => (l.eqTrans value).eqTrans u.eqSymm,
     ipra_fact [g,unit,v] => (g.eqTrans unit).eqTrans v.eqSymm⟩
  exact ipra_fact [ord,same] => same.eqTrans (ClassImage.label_principal (b := b) ord)

#print axioms RelativeNorm.kernel_tag
#print axioms RelativeNorm.kernel_zero

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
