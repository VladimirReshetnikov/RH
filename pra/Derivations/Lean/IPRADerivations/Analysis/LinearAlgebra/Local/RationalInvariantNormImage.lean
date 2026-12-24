import IPRADerivations.Analysis.LinearAlgebra.Local.RationalActionNormImage

/-! # An invariant element norm assigns the same norm ideal after transport -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open RationalMatrixAlgebra (matEq_trans matEq_symm)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {ν : PTm 2}
variable {n m S P X Y A J : PTm 1}

theorem PeriodicAction.transport_image (t : PeriodicAction M x p S n)
    (h : RelativeNorm M x p q ν m) (f : ActionInvariant M x p q S ν)
    (g : NormImage M x p q ν A J) :
    NormImage M x p q ν (actionIdeal p S n A) J := by
  refine ⟨t.ideal g.source,g.full,?_,?_⟩
  · intro Y y
    obtain ⟨X,u,eq⟩ := t.onto g.source y
    have v := t.push g.source u
    have w := h.congr v.integral y.integral eq
    apply (g.image u).congr h.target g.full (h.integral y.integral)
    exact ipra_fact [w,r := f u.integral] => matEq_trans (matEq_symm r) w
  · intro L b s l ib is' test
    apply g.transfer l ib is'
    intro X u
    exact (test (t.push g.source u)).congr (f u.integral)

#print axioms PeriodicAction.transport_image

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
