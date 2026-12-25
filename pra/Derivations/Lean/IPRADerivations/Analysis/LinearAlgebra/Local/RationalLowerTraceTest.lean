import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRelativeTrace
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitRealSum
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPullbackError

/-! # Transporting the real sum test from the lower field -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1580000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

open RationalCosetCode (factorMatrix)
open RationalEmbeddedLength (entries)
open RationalMatrixAlgebra (matMul)
open RationalMatrixScaling (scaleMat)
open RationalMatrixTraceAndProjectors (matSub)
open RationalSignedInteger (natCode)
open RationalSignedTranspose (evenRow evenPrefix)
open RationalEmbeddedLength (pullback_error)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {S P I n : PTm 1}
variable {U V : PTm 2} {m β G Q H : PTm 1}

/-- The first block need only reproduce the functional on the lower
basis. The error grows by a factor computed from the relative trace. -/
theorem CyclicInclusion.trace_error (c : CyclicInclusion M x p q S P I n)
    (s : (PlaceRows.orbit U V (transportMatrix p p S) p.d).stacked M x n m G p.d)
    (dim : (p.d ≐ two*(n*m)) ∈ theory M x)
    (base : entries (matSub (scaleMat (natCode Q) β one q.d)
      (matMul (evenPrefix G p.d m) (factorMatrix p.basis I p.d q.d) one p.d q.d)
      one q.d) one q.d H ∈ theory M x) :
    let W := relativeTrace p q S P n
    entries (matSub (scaleMat (natCode Q) (matMul β W one q.d p.d) one p.d)
      (matMul (evenRow p.d) G one p.d p.d) one p.d)
      one p.d (q.d*(H*succ (RationalEntryHeight.height W q.d p.d))) ∈ theory M x := by
  exact ipra_fact [fac := c.trace_factor,sum := s.orbit_sum dim,base] =>
    pullback_error fac sum base

#print axioms CyclicInclusion.trace_error

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
