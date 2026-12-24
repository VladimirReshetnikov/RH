import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicExtension
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKroneckerNorm

/-! # Cyclic norms from repeated regular blocks on fixed elements -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCyclicProduct
open RationalCyclicAction (power)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalMatrixAlgebra (matEq matMul identityMat)
open RationalKroneckerProduct (matKron)
open RationalStarAlgebraTraceForm (regRep)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {S P n X Y Z a : PTm 1}

theorem CyclicExtension.of_blocks (projection : UnitalTransport M x p q P)
    (generator : UnitalTransport M x p p S)
    (positive : le one n ∈ theory M x) (dim : (p.d ≐ n * q.d) ∈ theory M x)
    (act : respects p.E S p.d ∈ theory M x)
    (period : matEq (power S p.d n) (identityMat p.d) p.d p.d ∈ theory M x)
    (projects : ∀ {X}, integerRect X p.d one ∈ theory M x →
    matEq (matMul S X p.d p.d one) X p.d one ∈ theory M x →
    preservesAction p q P X ∈ theory M x)
    (repeated : ∀ {X}, integerRect X p.d one ∈ theory M x →
    matEq (matMul S X p.d p.d one) X p.d one ∈ theory M x →
    matEq (regRep p.E p.d X) (matKron (identityMat n)
      (regRep q.E q.d (matMul P X q.d p.d one)) n n q.d q.d) p.d p.d ∈ theory M x) :
    CyclicExtension M x p q S P n := by
  refine ⟨projection,generator,positive,dim,act,period,projects,?_⟩
  intro X ix fixed
  ipra_derive [oq := projection.target,ip := projection.integral,ix,dim,h := repeated ix fixed]
  exact norm_kronecker oq.andE₂.andE₁ (integer_mul ip ix) dim h

#print axioms CyclicExtension.of_blocks

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
