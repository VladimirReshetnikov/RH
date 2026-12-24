import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTransportPeriod
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicActionTest
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicRelativeNorm

/-! # From an original cyclic action to the norm of the enlarged orders -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCyclicProduct
open RationalCyclicAction (power)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalMatrixAlgebra (matEq matMul identityMat)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {S P n X Y Z a : PTm 1}

/-- Cyclic action and fixed-element laws in the original integral coordinates. -/
structure CyclicExtension (M : PRAModel) (x : M.V) (p q : OrderProgram) (S P n : PTm 1) : Prop where
  projection : UnitalTransport M x p q P
  generator : UnitalTransport M x p p S
  positive : le one n ∈ theory M x
  dimension : (p.d ≐ n * q.d) ∈ theory M x
  action : respects p.E S p.d ∈ theory M x
  period : matEq (power S p.d n) (identityMat p.d) p.d p.d ∈ theory M x
  projects : ∀ {X}, integerRect X p.d one ∈ theory M x →
    matEq (matMul S X p.d p.d one) X p.d one ∈ theory M x →
    preservesAction p q P X ∈ theory M x
  norm_power : ∀ {X}, integerRect X p.d one ∈ theory M x →
    matEq (matMul S X p.d p.d one) X p.d one ∈ theory M x →
    (norm p.E p.d X ≐ pw (norm q.E q.d (matMul P X q.d p.d one)) n) ∈ theory M x

theorem CyclicExtension.descent (c : CyclicExtension M x p q S P n) :
    CyclicDescent M x p q (transportMatrix p p S) P n := by
  have law := action_of_respects (p := p) c.generator.source c.action
  have t := c.generator.matrix law
  have ib := ipra_fact [op := c.generator.source] => (OrderProgram.basis_data (p := p) op).andE₁
  refine ⟨c.projection,c.positive,c.dimension,t.1,t.2.2.1,c.generator.respects_matrix c.action,
    c.generator.period law c.period,?_,?_⟩
  · intro X ix fix
    exact c.projects (ipra_fact [ib,ix] => integer_mul ib ix) (c.generator.fixed law fix)
  · intro X ix fix
    exact c.norm_power (ipra_fact [ib,ix] => integer_mul ib ix) (c.generator.fixed law fix)

theorem CyclicExtension.relativeNorm (c : CyclicExtension M x p q S P n) :
    RelativeNorm M x p.enlarged q.enlarged (cyclicReader p q (transportMatrix p p S) P n) n :=
  c.descent.relativeNorm

#print axioms CyclicExtension.descent
#print axioms CyclicExtension.relativeNorm

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
