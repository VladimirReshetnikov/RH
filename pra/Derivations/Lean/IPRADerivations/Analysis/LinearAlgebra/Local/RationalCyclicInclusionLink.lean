import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicNormImage
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalHomothetyPreimage

/-! # The inclusion preserves scaled products and nonzero integral columns

Apply the product law to an adjugate preimage of the unit. The result
is a positive multiple of the upper unit, so neither factor can vanish. -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCoupled (algMul_comm)
open RationalDivision (rationalEq_refl)
open RationalGaugeMinimum (image_adjugate)
open RationalIntegralAdjugate (adj)
open RationalIntegralBlocks (integerRect integer_regular)
open RationalMatrixAlgebra (matEq matEq_trans matMul matMul_replace_left matMul_replace_right)
open RationalMatrixScaling (scaleMat scaleMat_mul_left scaleMat_congr_matEq)
open RationalOrthogonalBasis (vecZero)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul regRep)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {S P I n : PTm 1}

theorem CyclicInclusion.include_link (c : CyclicInclusion M x p q S P I n) (U X Y r : PTm 1)
    (eq : matEq (algMul q.enlarged.E q.d U X)
      (scaleMat (natCode r) Y q.d one) q.d one ∈ theory M x) :
    let V := transportMatrix q p I
    matEq (algMul p.enlarged.E p.d (matMul V U p.d q.d one) (matMul V X p.d q.d one))
      (scaleMat (natCode r) (matMul V Y p.d q.d one) p.d one) p.d one ∈ theory M x := by
  intro V
  ipra_derive [law := (c.inclusion.matrix c.law).2.2.2 U,eq]
  exact ipra_chain matEq_trans [matMul_replace_left X one law,matMul_replace_right V p.d eq,
    scaleMat_mul_left (natCode r) V Y p.d q.d one]

theorem CyclicInclusion.include_live (c : CyclicInclusion M x p q S P I n) {U : PTm 1}
    (iu : integerRect U q.d one ∈ theory M x) (lu : neg (vecZero U q.d) ∈ theory M x) :
    neg (vecZero (matMul (transportMatrix q p I) U p.d q.d one) p.d) ∈ theory M x := by
  let X := matMul (adj (regRep q.enlarged.E q.d U) q.d) q.enlarged.e q.d q.d one
  have h := c.cyclic.relativeNorm
  have pos := ipra_fact [oq := h.target,lu] => norm_nonzero oq.andE₁ lu
  have eq := c.include_link X U q.enlarged.e (norm q.enlarged.E q.d U) (by
    ipra_derive [oq := h.target,iu,pos]
    exact matEq_trans (algMul_comm oq.andE₁.andE₁ X U)
      (image_adjugate q.enlarged.e (integer_regular oq.andE₂.andE₁ iu) pos))
  ipra_derive [op := h.source,pos,eq,unit := (c.inclusion.matrix c.law).2.2.1]
  exact preimage_live pos (unit_live op.andE₁.andE₁.andE₁ op.andE₂.andE₂.andE₂.andE₂)
    (matEq_trans eq (scaleMat_congr_matEq (rationalEq_refl _) unit))

#print axioms CyclicInclusion.include_link
#print axioms CyclicInclusion.include_live

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
