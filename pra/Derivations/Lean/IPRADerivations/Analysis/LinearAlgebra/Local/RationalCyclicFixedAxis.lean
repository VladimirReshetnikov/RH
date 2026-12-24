import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFirstBlockRegular
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicExtension

/-! # First-block maps from the action on a cyclic power basis -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCyclicProduct
open RationalCyclicAction (power)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matEq matMul identityMat matEq_trans matEq_symm)
open RationalKroneckerProduct (matKron)
open RationalStarAlgebraTraceForm (regRep regRep_congr_matEq)
open RationalFirstBlock

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {S n X Y : PTm 1}

/-- Original block coordinates. The first block represents the smaller order.
Only the forward direction of the fixed-axis criterion is needed. -/
structure CyclicFixedAxis (M : PRAModel) (x : M.V) (p q : OrderProgram) (S n : PTm 1) : Prop where
  generator : UnitalTransport M x p p S
  target : orderData q.E q.e q.d q.D ∈ theory M x
  positive : le one n ∈ theory M x
  dimension : (p.d ≐ n * q.d) ∈ theory M x
  action : respects p.E S p.d ∈ theory M x
  period : matEq (power S p.d n) (identityMat p.d) p.d p.d ∈ theory M x
  unit : matEq (matMul (inclusion n q.d) q.e p.d q.d one) p.e p.d one ∈ theory M x
  regular : ∀ Y, matEq (regRep p.E p.d (matMul (inclusion n q.d) Y p.d q.d one))
    (matKron (identityMat n) (regRep q.E q.d Y) n n q.d q.d) p.d p.d ∈ theory M x
  axis : ∀ {X}, integerRect X p.d one ∈ theory M x →
    matEq (matMul S X p.d p.d one) X p.d one ∈ theory M x →
    matEq (matMul (inclusion n q.d) (matMul (projection n q.d) X q.d p.d one) p.d q.d one) X p.d one ∈ theory M x

theorem CyclicFixedAxis.repeated (c : CyclicFixedAxis M x p q S n) (ix : integerRect X p.d one ∈ theory M x)
    (fix : matEq (matMul S X p.d p.d one) X p.d one ∈ theory M x) :
    matEq (regRep p.E p.d X) (matKron (identityMat n) (regRep q.E q.d
      (matMul (projection n q.d) X q.d p.d one)) n n q.d q.d) p.d p.d ∈ theory M x := by
  ipra_derive [ax := c.axis ix fix,r := c.regular (matMul (projection n q.d) X q.d p.d one)]
  exact matEq_trans (regRep_congr_matEq (E := p.E) (matEq_symm ax)) r

theorem CyclicFixedAxis.project (c : CyclicFixedAxis M x p q S n) :
    UnitalTransport M x p q (projection n q.d) := by
  refine ⟨c.generator.source,c.target,?_,?_⟩
  · exact ipra_fact [hn := c.positive,dim := c.dimension] => projection_integer hn dim
  · exact ipra_fact [hn := c.positive,dim := c.dimension,u := c.unit] => first_block_unit hn dim u

theorem CyclicFixedAxis.embed (c : CyclicFixedAxis M x p q S n) :
    UnitalTransport M x q p (inclusion n q.d) := by
  refine ⟨c.target,c.generator.source,?_,c.unit⟩
  exact ipra_fact [hn := c.positive,dim := c.dimension] => inclusion_integer hn dim

#print axioms CyclicFixedAxis.repeated
#print axioms CyclicFixedAxis.project
#print axioms CyclicFixedAxis.embed

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
