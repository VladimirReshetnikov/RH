import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTraceRetraction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFixedOrbitSum
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeFactor

/-! # Factoring the orbit sum through the original lower basis -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1900000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

open RationalCosetCode (factorMatrix)
open RationalCyclicProduct (scaledOrbit scaledOrbit_fixed)
open RationalMatrixAlgebra (matMul matEq matEq_trans matMul_replace_right matMul_inverse_pair_left)
open RationalMatrixScaling (scaleMat)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left)
open RationalSignedInteger (natCode)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {S P I n : PTm 1}

/-- Project the trace into the original lower basis. The numerator of
the upper basis change contributes one factor of p.denom. -/
def relativeTrace (p q : OrderProgram) (S P n : PTm 1) :=
  let A := scaledOrbit (transportMatrix p p S) p.d one n
  matMul P (matMul p.basis A p.d p.d p.d) q.d p.d p.d

theorem CyclicInclusion.trace_factor (c : CyclicInclusion M x p q S P I n) :
    matEq (matMul (factorMatrix p.basis I p.d q.d) (relativeTrace p q S P n) p.d q.d p.d)
      (scaledOrbit (transportMatrix p p S) p.d one n) p.d p.d ∈ theory M x := by
  ipra_derive [op := c.cyclic.generator.source,ret := c.trace_retract]
  have nz := (OrderProgram.basis_data (p := p) op).andE₂.andE₁
  exact matEq_trans (matMul_replace_right (ratInv p.basis p.d) p.d ret)
    (matMul_inverse_pair_left _ p.d (ratInv_mul_left p.basis p.d nz))

theorem CyclicInclusion.trace_unit (c : CyclicInclusion M x p q S P I n) :
    matEq (matMul (relativeTrace p q S P n) p.enlarged.e q.d p.d one)
      (scaleMat (natCode n) (scaleMat (natCode p.denom) q.e q.d one) q.d one)
      q.d one ∈ theory M x := by
  unfold relativeTrace
  ipra_derive [op := c.cyclic.generator.source,fix := c.cyclic.descent.unit,
    unit := c.cyclic.projection.unit]
  have basis := (OrderProgram.basis_data (p := p) op).andE₂.andE₂
  ipra_mat_expr [scaledOrbit_fixed n fix,basis,unit]

#print axioms CyclicInclusion.trace_factor
#print axioms CyclicInclusion.trace_unit

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
