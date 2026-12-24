import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPeakEnvelope

/-! # A unit concentrated at a specified place -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1700000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {g : PlaceRows}
variable {n q G d r X L i j Q R J B v : PTm 1}

/-- At fixed J and B the normalized constant is independent of X, Q
and the matrix used to put the selected pair first. -/
theorem PeakTests.estimates (a : PeakTests M x p g n q r X Q R J B)
    (h : PeakLayout M x g n q G p.d r X (J*Q) i j) :
    let w := peakUnit p.E p.e p.d p.D G X r
    UnitColumn M x p w ∧
      SeedEnvelope M x g n q p.d r X (peakConstant p J B * Q) i j w := by
  obtain ⟨unit,cap⟩ := a.column h
  exact ⟨unit,a.envelope_of_bound h cap⟩

#print axioms PeakTests.estimates

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
