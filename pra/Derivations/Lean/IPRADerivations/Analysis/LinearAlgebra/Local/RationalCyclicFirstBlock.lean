import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicFixedAxis
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicBlockAction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicNormImage

/-! # Relative norm from the first-block description of the fixed axis -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open RationalCyclicProduct
open RationalFirstBlock

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {S n X Y : PTm 1}

theorem CyclicFixedAxis.extension (c : CyclicFixedAxis M x p q S n) :
    CyclicExtension M x p q S (projection n q.d) n := by
  refine CyclicExtension.of_blocks c.project c.generator c.positive c.dimension c.action
    c.period ?_ c.repeated
  intro X ix fix
  ipra_derive [dim := c.dimension,eq := c.repeated ix fix]
  exact first_block_project dim eq

theorem CyclicFixedAxis.included (c : CyclicFixedAxis M x p q S n) :
    CyclicInclusion M x p q S (projection n q.d) (inclusion n q.d) n := by
  refine ⟨c.extension,c.embed,?_,c.axis⟩
  intro Y
  ipra_derive [dim := c.dimension,eq := c.regular Y]
  exact first_block_lift dim eq

theorem CyclicFixedAxis.relativeNorm (c : CyclicFixedAxis M x p q S n) :
    RelativeNorm M x p.enlarged q.enlarged (cyclicReader p q (transportMatrix p p S) (projection n q.d) n) n :=
  c.extension.relativeNorm

#print axioms CyclicFixedAxis.extension
#print axioms CyclicFixedAxis.included
#print axioms CyclicFixedAxis.relativeNorm

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
