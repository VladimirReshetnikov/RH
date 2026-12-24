import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitChoices
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalAdjustedOrbit

/-! # Cancel a common nonzero factor in a unit coboundary -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1550000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalStarAlgebraTraceForm (algMul subst_algMul)
open RationalMatrixAlgebra (matEq matMul)
open RationalKernelProduct (cancel_left)
open RationalOrthogonalBasis (vecZero)

variable {M : PRAModel} {x : M.V} {p : OrderProgram}
variable {S n h m η θ a b v w w' : PTm 1} {T U V : PTm 2}

theorem UnitRelated.cancel (t : PeriodicAction M x p S n)
    (live : neg (vecZero v p.d) ∈ theory M x)
    (r : UnitRelated M x p S (algMul p.E p.d v w) (algMul p.E p.d v w')) :
    UnitRelated M x p S w w' := by
  obtain ⟨z,iz,nz,eq⟩ := r
  refine ⟨z,iz,nz,?_⟩
  ipra_derive [ord := t.source,live,eq]
  apply cancel_left (norm_nonzero ord.andE₁ live)
  change _ ⊢[PRAAx] matEq
    (algMul p.E p.d v (algMul p.E p.d w' (matMul S z p.d p.d one)))
    (algMul p.E p.d v (algMul p.E p.d w z)) p.d one
  ipra_alg_expr ord.andE₁.andE₁ with [eq]
  linear_combination eq

#print axioms UnitRelated.cancel

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
