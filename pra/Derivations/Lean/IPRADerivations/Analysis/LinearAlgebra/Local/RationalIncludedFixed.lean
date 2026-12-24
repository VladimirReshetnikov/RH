import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicNormImage

/-! # Transporting an inclusion whose image is fixed pointwise -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1650000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCyclicProduct
open RationalMatrixAlgebra
open RationalSignedInteger (natCode)
open RationalDivision (rationalEq_refl)
open RationalKernelProduct (cancel_left)
open RationalLevelBasis (cancel_scale)
open RationalMatrixScaling (scaleMat_mul_left scaleMat_congr_matEq)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {S P I n : PTm 1}

theorem CyclicInclusion.included_fixed (c : CyclicInclusion M x p q S P I n)
    (orig : matEq (matMul S I p.d p.d q.d) I p.d q.d ∈ theory M x) :
    let V := transportMatrix q p I
    matEq (matMul (transportMatrix p p S) V p.d p.d q.d) V p.d q.d ∈ theory M x := by
  intro V
  have gen := c.cyclic.generator
  have law := action_of_respects (p := p) gen.source c.cyclic.action
  ipra_derive [ord := gen.source,move := gen.commute law,inc := (c.inclusion.matrix c.law).2.1,orig]
  have eq := ipra_chain matEq_trans [
    matEq_symm (scaleMat_mul_left (natCode (transportDen q p)) p.basis V p.d p.d q.d),
    matMul_congr_right p.basis p.d p.d q.d (matEq_symm inc),
    transport_basis (q := p) q I ord]
  apply cancel_left (OrderProgram.basis_data (p := p) ord).andE₂.andE₁
  refine matEq_trans (matMul_replace_left V q.d move) ?_
  refine matEq_trans (matMul_assoc S p.basis V p.d p.d p.d q.d) ?_
  apply cancel_scale (transport_positive (q := p) q ord)
  exact ipra_chain matEq_trans [
    matEq_symm (scaleMat_mul_left _ S _ _ _ _),
    matMul_congr_right S p.d p.d q.d eq,
    scaleMat_mul_left _ S _ _ _ _,
    scaleMat_congr_matEq (rationalEq_refl _)
      (matEq_trans (matEq_symm (matMul_assoc S I q.basis p.d p.d q.d q.d))
        (matMul_congr_left q.basis p.d q.d q.d orig)),
    matEq_symm eq]

#print axioms CyclicInclusion.included_fixed

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
