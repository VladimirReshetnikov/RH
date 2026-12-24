import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassNormCongruence
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassResidueIndex

/-! # The joint image of residue and relative norm tags -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalMatrixAlgebra (identityMat)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {ν : PTm 2} {n : PTm 1} {k r i j B J : PTm 1}
open RationalIntegralAdjugate (weight)
open RationalCosetCode (weight_id)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_one)

variable {F : PTm 2} {m T S R H I U L : PTm 1}

def OrderProgram.normTags (p q : OrderProgram) (F ν : PTm 2) (n k : PTm 1) : ClassImage :=
  ⟨p.E,p.e,p.d,p.D,classResidueTag p.E p.e p.d p.D k F,normReader p q ν n k⟩

theorem RelativeNorm.product_congruence (h : RelativeNorm M x p q ν n)
    (t : NormTag M x p.E p.d r F) (c : ClassPresentations M x p.E p.e p.d p.D k)
    (hr : dvd r k ∈ theory M x) :
    (p.normTags q F ν n k).ProductCongruence M x k :=
  ClassImage.product_congruence h.source c (t.congruence c h.source hr) (h.congruence c)

theorem RelativeNorm.unit_tags (h : RelativeNorm M x p q ν n)
    (t : NormTag M x p.E p.d r F) (c : ClassPresentations M x p.E p.e p.d p.D k)
    (hr : dvd r k ∈ theory M x) :
    let b := p.normTags q F ν n k
    (inst2 b.F b.principal (var 0) ≐ inst2 F one (var 0)) ∈ theory M x ∧
    (inst2 b.G b.principal (var 0) ≐ classIndex q.E q.e q.d q.D (identityMat q.d)) ∈ theory M x := by
  have cop : (gcd r (weight (identityMat p.d) p.d) ≐ one) ∈ theory M x := by
    ipra_derive []
    exact (Gcd.congrGcd (.eqRefl r) (weight_id p.d)).eqTrans (coprime_one r)
  refine ⟨?_,?_⟩
  · ipra_derive [f := t.index c h.source hr h.order.source cop]
    exact f.eqTrans (congrInst2 F (weight_id p.d) (.eqRefl _))
  · change (inst2 (normReader p q ν n k) (classIndex p.E p.e p.d p.D (identityMat p.d)) (var 0) ≐ _) ∈ theory M x
    rw [normReader_at]
    exact h.principal c

#print axioms RelativeNorm.product_congruence
#print axioms RelativeNorm.unit_tags

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
