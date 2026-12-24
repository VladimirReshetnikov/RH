import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRelativeTrace
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDualClearing

/-! # Pulling a nonzero functional up the relative trace -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

open RationalBlockTriangular (zeroMat matMul_zero_pair_left)
open RationalLevelBasis (cancel_scale)
open RationalMatrixAlgebra (matEq matMul matMul_congr_right
  matEq_trans matEq_symm)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {S P I n : PTm 1}
variable {β : PTm 1}

/-- A functional nonzero on the unit of the lower order stays nonzero
after composition with the relative trace. -/
theorem CyclicInclusion.trace_live (c : CyclicInclusion M x p q S P I n)
    (live : neg (matEq (matMul β q.e one q.d one) (zeroMat one one) one one) ∈ theory M x) :
    neg (matEq (matMul β (relativeTrace p q S P n) one q.d p.d) (zeroMat one p.d) one p.d)
      ∈ theory M x := by
  have den := ipra_fact [op := c.cyclic.generator.source] =>
    (OrderProgram.chosen (p := p) op).andE₂.andE₁
  ipra_derive [live,den,pos := c.cyclic.positive,unit := c.trace_unit]
  ipra_enter [off] with [live,den,pos,unit]
  apply live.impE
  apply cancel_scale den
  apply cancel_scale pos
  have eq := matEq_trans (matEq_symm (matMul_congr_right β one q.d one unit))
    (matMul_zero_pair_left p.enlarged.e one off)
  refine matEq_trans (matEq_trans ?_ eq) ?_
  · ipra_mat_expr
  · ipra_mat_expr

#print axioms CyclicInclusion.trace_live

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
