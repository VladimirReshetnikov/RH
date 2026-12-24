import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNormImage

/-! # Relative norms and ideal membership tests respect matrix equality -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matEq matEq_trans matEq_symm matMul_congr_right)
open RationalStarAlgebraTraceForm (algCoords_regRep regRep)
open RationalMatrixScaling (scaleMat_one)
open RationalMatrixValuation (nat_scale_congr)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {ν : PTm 2}
variable {n S P X Y A J L t s : PTm 1}

theorem ScalesInto.congr (z : ScalesInto M x q L t s X) (eq : matEq X Y q.d one ∈ theory M x) :
    ScalesInto M x q L t s Y := by
  obtain ⟨W,w,f⟩ := z
  refine ⟨_,w,?_⟩
  ipra_derive [eq,f]
  exact matEq_trans (matMul_congr_right (regRep q.E q.d t) q.d q.d one (matEq_symm eq)) f

theorem RelativeNorm.congr (h : RelativeNorm M x p q ν n)
    (ix : integerRect X p.d one ∈ theory M x) (iy : integerRect Y p.d one ∈ theory M x)
    (eq : matEq X Y p.d one ∈ theory M x) :
    matEq (inst2 ν X (var 0)) (inst2 ν Y (var 0)) q.d one ∈ theory M x := by
  have ie := ipra_fact [ord := h.source] => ord.andE₂.andE₂.andE₁
  have f := h.link (m := one) (by ipra_derive []; exact le_refl one) ix ie iy (by
    ipra_derive [ord := h.source,eq]
    exact ipra_chain matEq_trans [algCoords_regRep p.E p.e p.d X ord.andE₁.andE₁.andE₁,
      eq,matEq_symm (scaleMat_one Y p.d one)])
  let Z := inst2 ν X (var 0)
  ipra_derive [ord := h.target,u := h.unit,f]
  exact ipra_chain matEq_trans [
    matEq_symm (algCoords_regRep q.E q.e q.d Z ord.andE₁.andE₁.andE₁),
    matMul_congr_right (regRep q.E q.d Z) q.d q.d one (matEq_symm u),f,
    nat_scale_congr _ _ _ (pw_base_one n),scaleMat_one _ _ _]

#print axioms ScalesInto.congr
#print axioms RelativeNorm.congr

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
