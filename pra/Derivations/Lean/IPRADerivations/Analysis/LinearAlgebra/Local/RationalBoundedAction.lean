import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTransportedColumn
import IPRADerivations.Foundations.GeneratedModels.Membership
import IPRADerivations.Foundations.GeneratedModels.TermInduction

/-! # Transporting the entire regular representation -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_test_iff)
open RationalMatrixAlgebra (matMul matEq)
open RationalEmbeddedLength (entries subst_column)
open RationalStarAlgebraTraceForm (isCommRatAlg regRep)

/-- Each basis multiplication is represented in the new coordinates
by a matrix with entries bounded by C. The coordinates can be redundant. -/
def CoordinateAction (M : PRAModel) (x : M.V) (E F d m C : PTm 1) : Prop :=
  ∀ j, lt j d ∈ theory M x → ∃ T,
    matEq (matMul F (entry E j) m d d) (matMul T F m m d) m d ∈ theory M x ∧
      entries T m m C ∈ theory M x

variable {M : PRAModel} {x : M.V} {E e F d m C v w H : PTm 1}

theorem CoordinateAction.columns (a : CoordinateAction M x E F d m C)
    (alg : isCommRatAlg E e d ∈ theory M x)
    (cap : entries (matMul F v m d one) m one H ∈ theory M x) :
    entries (matMul F (regRep E d v) m d d) m d (m * (C * H)) ∈ theory M x := by
  rw [entries,bounded_test_iff M x]
  case q => exact .all _ (.qf trivial)
  simp only [subst_column,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  intro j hj
  obtain ⟨T,eq,b⟩ := a j hj
  exact ipra_fact [alg,hj,eq,b,cap] => transported_column alg hj eq b cap

#print axioms CoordinateAction.columns

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
