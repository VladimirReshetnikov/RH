import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNormImage
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNormImageAlgebra

/-! # Transferring a test on products after fixing the first factor -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalIntegralBlocks (integerRect)
open RationalStarAlgebraTraceForm (algMul)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {ν : PTm 2} {n : PTm 1} {A B J L X Y Z U m t s : PTm 1} {C : PTm 1}

theorem NormImage.transfer_factor (g : NormImage M x p q ν B J)
    (h : RelativeNorm M x p q ν n) (c : IdealProduct M x p.E p.d A B C)
    (l : fullIdeal q.E L q.d ∈ theory M x)
    (it : integerRect t q.d one ∈ theory M x) (is' : integerRect s q.d one ∈ theory M x)
    (test : ∀ {Z}, InIdeal M x C p.d Z → ScalesInto M x q L t s (inst2 ν Z (var 0)))
    (u : InIdeal M x A p.d X) (z : InIdeal M x J q.d Z) :
    ScalesInto M x q L (algMul q.E q.d t (inst2 ν X (var 0))) s Z := by
  have iu := h.integral u.integral
  have i := ipra_fact [b := h.target,it,iu] => integer_product b.andE₂.andE₁ it iu
  refine g.transfer l i is' ?_ z
  intro Y y
  obtain ⟨W,w,eq⟩ := test (c.mul u y)
  refine ⟨W,w,?_⟩
  ipra_derive [b := h.target,mul := h.mul u.integral y.integral,eq]
  exact transfer_product b.andE₁.andE₁ mul eq

#print axioms NormImage.transfer_factor

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
