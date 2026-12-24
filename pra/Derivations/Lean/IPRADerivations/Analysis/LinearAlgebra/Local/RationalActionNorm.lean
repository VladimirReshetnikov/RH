import IPRADerivations.Analysis.LinearAlgebra.Local.RationalActionReader
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicDescent
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicProductConjugate
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRelativeNorm

/-! # A periodic algebra action gives a degree-one norm -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCyclicProduct
open RationalCyclicAction (power)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalMatrixAlgebra (matEq matEq_trans matMul identityMat)
open RationalMatrixValuation (nat_scale_congr)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {S P n X Y Z a : PTm 1}

/-- A unital integral action of positive period on a single order. -/
structure PeriodicAction (M : PRAModel) (x : M.V) (p : OrderProgram) (S n : PTm 1) : Prop where
  source : orderData p.E p.e p.d p.D ∈ theory M x
  positive : le one n ∈ theory M x
  integral : integerRect S p.d p.d ∈ theory M x
  unit : matEq (matMul S p.e p.d p.d one) p.e p.d one ∈ theory M x
  action : respects p.E S p.d ∈ theory M x
  period : matEq (power S p.d n) (identityMat p.d) p.d p.d ∈ theory M x

theorem CyclicDescent.periodic (h : CyclicDescent M x p q S P n) :
    PeriodicAction M x p.enlarged S n :=
  ⟨h.source,h.positive,h.integral,h.unit,h.action,h.period⟩

theorem PeriodicAction.relativeNorm (t : PeriodicAction M x p S n) :
    RelativeNorm M x p p (actionReader S p.d) one := by
  refine ⟨t.source,t.source,?_,?_,?_,?_⟩
  · intro X ix
    rw [actionReader_at]
    exact ipra_fact [is' := t.integral,ix] => integer_mul is' ix
  · rw [actionReader_at]
    exact t.unit
  · intro X ix
    rw [actionReader_at]
    ipra_derive [ord := t.source,is' := t.integral,act := t.action,hn := t.positive,
      per := t.period,ix]
    exact conjugate_norm ord is' act hn per ix
  · intro X Y Z m _ _ _ _ eq
    simp only [actionReader_at]
    ipra_derive [ord := t.source,act := t.action,eq]
    exact matEq_trans (action_product ord.andE₁.andE₁ act eq)
      (nat_scale_congr _ p.d one (Common.pw_one m).eqSymm)

#print axioms CyclicDescent.periodic
#print axioms PeriodicAction.relativeNorm

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
