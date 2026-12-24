import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicDescent
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicProductRotate

/-! # Invariance of the projected cyclic norm under its generator -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCyclicProduct (orbitProduct_invariant)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalLevelBasis (cancel_scale)
open RationalMatrixAlgebra (matEq matMul matEq_trans matEq_symm matMul_congr_right)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {S P n X : PTm 1}

theorem CyclicDescent.invariant (h : CyclicDescent M x p q S P n)
    (ix : integerRect X p.d one ∈ theory M x) :
    matEq (cyclicValue p q S P n (matMul S X p.d p.d one))
      (cyclicValue p q S P n X) q.d one ∈ theory M x := by
  have iy := ipra_fact [is' := h.integral,ix] => integer_mul is' ix
  ipra_derive [ord := h.source,oq := h.projection.target,act := h.action,u := h.unit,
    per := h.period,left := (h.value iy).2,right := (h.value ix).2]
  have eq := orbitProduct_invariant X ord.andE₁.andE₁ act u per
  apply cancel_scale (transport_positive (q := q) p oq)
  exact ipra_chain matEq_trans [matEq_symm left,
    matMul_congr_right (transportNum p q P) q.d p.d one eq,right]

#print axioms CyclicDescent.invariant

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
