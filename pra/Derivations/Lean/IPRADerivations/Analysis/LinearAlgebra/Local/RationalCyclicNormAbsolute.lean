import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicDescent
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicProductNorm
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBasisTransportNorm
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.RationalNonnegativePowerOrder

/-! # Reflect equality of absolute norms through the degree power -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCyclicProduct
open RationalCyclicAction (power)
open RationalIntegralBlocks (integerRect)
open RationalNonnegativePowerOrder (natural_power_order_reflect)
open RationalMatrixAlgebra (matEq matMul)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {S P n X Y Z a : PTm 1}

theorem CyclicDescent.fixed_norm (h : CyclicDescent M x p q S P n) (ix : integerRect X p.d one ∈ theory M x)
    (fix : matEq (matMul S X p.d p.d one) X p.d one ∈ theory M x) :
    (norm p.enlarged.E p.d X ≐
      pw (norm q.enlarged.E q.d (transportValue p q P X)) n) ∈ theory M x := by
  obtain ⟨iy,eq⟩ := h.projection.value ix (h.projects ix fix)
  ipra_derive [op := h.projection.source,oq := h.projection.target,ip := h.projection.integral,
    ix,iy,dim := h.dimension,old := h.norm_power ix fix,eq]
  exact transport_norm (p := p) (q := q) op oq ip ix iy dim old eq

theorem CyclicDescent.absolute (h : CyclicDescent M x p q S P n) (ix : integerRect X p.d one ∈ theory M x) :
    (norm q.enlarged.E q.d (cyclicValue p q S P n X) ≐ norm p.enlarged.E p.d X) ∈ theory M x := by
  obtain ⟨iu,fix⟩ := h.product ix
  ipra_derive [ord := h.source,is' := h.integral,act := h.action,hn := h.positive,
    per := h.period,ix,proj := h.fixed_norm iu fix]
  have e := proj.eqSymm.eqTrans (orbitProduct_norm n ord is' act hn per ix)
  exact le_antisymm (natural_power_order_reflect _ _ n hn (Order.le_of_eq e))
    (natural_power_order_reflect _ _ n hn (Order.le_of_eq e.eqSymm))

#print axioms CyclicDescent.fixed_norm
#print axioms CyclicDescent.absolute

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
