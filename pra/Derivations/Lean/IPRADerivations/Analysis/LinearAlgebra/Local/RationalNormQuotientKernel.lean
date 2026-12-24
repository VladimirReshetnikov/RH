import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassJointQuotient
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNormTagsKernel

/-! # Testing a paired kernel modulo a second class image -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1650000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalMatrixAlgebra (identityMat)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {ν : PTm 2} {n : PTm 1} {k r i j B J : PTm 1}
open RationalIntegralAdjugate (weight)
open RationalCosetCode (latticeMem)

variable {F : PTm 2} {m T S R H I U L : PTm 1} {s : OrderProgram} {l z : PTm 1} {U' : PTm 2}

theorem RelativeNorm.joint_congruence (h : RelativeNorm M x p q ν n)
    (t : NormTag M x p.E p.d r F) (c : ClassPresentations M x p.E p.e p.d p.D k)
    (hr : dvd r k ∈ theory M x)
    (d : ClassPresentations M x q.E q.e q.d q.D l) (g : ClassHom M x s q z l U') :
    (jointQuotient p s q (classResidueTag p.E p.e p.d p.D k F) (normReader p q ν n k) U' l).ProductCongruence M x k :=
  (h.classHom c d).joint_congruence g (t.congruence c h.source hr)

theorem RelativeNorm.quotient_kernel_zero (h : RelativeNorm M x p q ν n)
    (t : NormTag M x p.E p.d r F) (c : ClassPresentations M x p.E p.e p.d p.D k)
    (hr : dvd r k ∈ theory M x)
    (d : ClassPresentations M x q.E q.e q.d q.D l) (g : ClassHom M x s q z l U')
    (dim : (p.d ≐ n * q.d) ∈ theory M x)
    (pair : kernelPair p.E p.e p.d T S R m H I U L ∈ theory M x)
    (j : fullIdeal q.E J q.d ∈ theory M x)
    (test : ∀ {V}, InIdeal M x (idealKernel p.E (identityMat p.d) p.d T m) p.d V →
      latticeMem J q.d (inst2 ν V (var 0)) ∈ theory M x)
    (size : (weight J q.d ≐ kernelDegree p.E (identityMat p.d) p.d T m) ∈ theory M x)
    (cop : (gcd r (kernelDegree p.E (identityMat p.d) p.d T m) ≐ one) ∈ theory M x)
    (value : (inst2 F (kernelDegree p.E (identityMat p.d) p.d T m) (var 0) ≐ inst2 F one (var 0)) ∈ theory M x)
    (hi : s.Active M x i)
    (image : (classIndex q.E q.e q.d q.D J ≐ inst2 U' i (var 0)) ∈ theory M x) :
    let b := jointQuotient p s q (classResidueTag p.E p.e p.d p.D k F) (normReader p q ν n k) U' l
    (b.label (b.shifted T m b.principal) ≐ zero) ∈ theory M x := by
  intro b
  have ord : orderData b.E b.e b.d b.D ∈ theory M x := h.source
  have live := ClassImage.principal_live (b := b) ord
  have hit := ClassImage.shifted_live ord pair live
  have f := h.classHom c d
  apply (f.joint_zero_iff g (classResidueTag p.E p.e p.d p.D k F) hit).mpr
  have l := t.kernel c h.source hr (ipra_fact [pair] => pair.andE₁)
    (ipra_fact [pair] => pair.andE₂.andE₂.andE₂.andE₁) cop
  have tag := h.kernel_tag dim c pair j test size
  exact ⟨ipra_fact [l,value,u := (h.unit_tags t c hr).1] => (l.eqTrans value).eqTrans u.eqSymm,
    i,hi,ipra_fact [tag,image] => tag.eqTrans image⟩

#print axioms RelativeNorm.joint_congruence
#print axioms RelativeNorm.quotient_kernel_zero

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
