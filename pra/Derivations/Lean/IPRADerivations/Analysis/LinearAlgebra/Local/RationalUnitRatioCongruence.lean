import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitCancellation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitLabelChange

/-! # Unit ratios respect equality of both columns -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalMatrixAlgebra (matEq matEq_trans matEq_symm matMul_congr_right)
open RationalStarAlgebraTraceForm (regRep)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {v w r s : PTm 1}

theorem UnitColumn.ratio_congr (a : UnitColumn M x p v) (b : UnitColumn M x p w)
    (c : UnitColumn M x p r) (d : UnitColumn M x p s)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (hv : matEq v r p.d one ∈ theory M x) (hw : matEq w s p.d one ∈ theory M x) :
    matEq (unitRatio p v w) (unitRatio p r s) p.d one ∈ theory M x := by
  apply a.cancel_right ord
  ipra_derive [left := (a.ratio b ord).2,right := (c.ratio d ord).2,hv,hw]
  exact ipra_chain matEq_trans with matEq_symm [left,hw,← right,
    ← matMul_congr_right (regRep p.E p.d (unitRatio p r s)) p.d p.d one hv]

#print axioms UnitColumn.ratio_congr

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
