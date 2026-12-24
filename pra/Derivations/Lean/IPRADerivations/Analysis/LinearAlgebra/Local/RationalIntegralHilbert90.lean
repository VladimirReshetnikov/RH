import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTwistedEigenvector
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicNormImage

/-! # Solving the cleared norm-one equation from a nonzero orbit sum -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1650000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCyclicProduct
open RationalBlockTriangular (zeroMat)
open RationalDivision (rationalEq_refl)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scaleMat_mul_left scaleMat_congr_matEq)
open RationalOrthogonalBasis (vecZero)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {S P I n U r : PTm 1}

theorem CyclicInclusion.scalar_product (c : CyclicInclusion M x p q S P I n)
    (iu : integerRect U p.d one ∈ theory M x)
    (hn : matEq (inst2 (cyclicReader p q (transportMatrix p p S) P n) U (var 0))
      (scaleMat (natCode (pw r n)) q.enlarged.e q.d one) q.d one ∈ theory M x) :
    matEq (orbitProduct p.enlarged.E p.enlarged.e (transportMatrix p p S) p.d U n)
      (scaleMat (natCode (pw r n)) p.enlarged.e p.d one) p.d one ∈ theory M x := by
  have unit := (c.inclusion.matrix c.law).2.2.1
  ipra_derive [image := c.norm_image iu,unit,hn]
  exact ipra_chain matEq_trans [
    matEq_symm image,
    matMul_congr_right (transportMatrix q p I) p.d q.d one hn,
    scaleMat_mul_left _ _ _ _ _ _,
    scaleMat_congr_matEq (rationalEq_refl _) unit]

theorem CyclicInclusion.solution_of_nonzero (c : CyclicInclusion M x p q S P I n)
    (iu : integerRect U p.d one ∈ theory M x)
    (hn : matEq (inst2 (cyclicReader p q (transportMatrix p p S) P n) U (var 0))
      (scaleMat (natCode (pw r n)) q.enlarged.e q.d one) q.d one ∈ theory M x)
    (nz : neg (matEq (scaledOrbit (twistedMatrix p.enlarged.E (transportMatrix p p S) p.d U)
      p.d r n) (zeroMat p.d p.d) p.d p.d) ∈ theory M x) :
    let V := transportMatrix p p S
    let γ := twistedWitness p.enlarged.E V p.d U r n
    (integerRect γ p.d one ⋏ neg (vecZero γ p.d) ⋏
      matEq (algMul p.enlarged.E p.d U (matMul V γ p.d p.d one))
        (scaleMat (natCode r) γ p.d one) p.d one) ∈ theory M x := by
  have t := c.cyclic.descent
  ipra_derive [ord := t.source,act := t.action,is' := t.integral,iu,per := t.period,
    prod := c.scalar_product iu hn,nz]
  exact twisted_solution ord.andE₁.andE₁ ord.andE₂.andE₁ act is' iu per prod nz

#print axioms CyclicInclusion.scalar_product
#print axioms CyclicInclusion.solution_of_nonzero

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
