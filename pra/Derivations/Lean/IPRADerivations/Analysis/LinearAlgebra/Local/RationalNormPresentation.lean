import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRelativeNorm
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealPresentation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitResidueNorm

/-! # A Bézout split for the relative norms of a presentation -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matEq)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul)
open RationalBlockTriangular (matAdd)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {ν : PTm 2} {n : PTm 1} {A B J L X Y Z U m t s : PTm 1}

theorem RelativeNorm.split (h : RelativeNorm M x p q ν n)
    (a : IdealPresentation M x p.E p.e p.d A m m X Y) :
    let μ := pw m n
    let α := inst2 ν X (var 0)
    let β := inst2 ν Y (var 0)
    ∃ γ P Q, integerRect P q.d one ∈ theory M x ∧ integerRect Q q.d one ∈ theory M x ∧
      integerRect γ q.d one ∈ theory M x ∧ (gcd μ (norm q.E q.d γ) ≐ one) ∈ theory M x ∧
      matEq (algMul q.E q.d α β) (scaleMat (natCode μ) γ q.d one) q.d one ∈ theory M x ∧
      matEq (matAdd (algMul q.E q.d γ P) (scaleMat (natCode μ) Q q.d one) q.d one)
        q.e q.d one ∈ theory M x := by
  obtain ⟨G,_,r⟩ := a.residue
  have ig := ipra_fact [r] => r.andE₂.andE₂.andE₁
  have hm := a.positive
  have cop : (gcd (pw m n) (norm q.E q.d (inst2 ν G (var 0))) ≐ one) ∈ theory M x := by
    ipra_derive [ord := h.source,hm,r,eq := h.absolute ig]
    unfold productResidue at r
    ipra_rcases r as ⟨_,_,iG,iw,_,err⟩
    exact (Gcd.congrGcd (.eqRefl _) eq).eqTrans (norm_coprime_power n ord.andE₁.andE₁.andE₁
      ord.andE₂.andE₁ ord.andE₂.andE₂.andE₁ hm iG iw err)
  have pos := ipra_fact [hm] => pw_one_le hm n
  obtain ⟨P,Q,ip,iq,eq⟩ := coprime_norm_split h.target pos (h.integral ig) cop
  have xy := ipra_fact [r] => r.andE₂.andE₂.andE₂.andE₂.andE₁
  exact ⟨_,P,Q,ip,iq,h.integral ig,cop,h.link hm a.integral.1 a.integral.2 ig xy,eq⟩

#print axioms RelativeNorm.split

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
