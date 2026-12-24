import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitEnvelope
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPeakFamily

/-! # Evaluation bounds throughout the orbit of computed seeds -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1950000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n q i j r X L : PTm 1}
variable {U W V : PTm 2}
variable {Q R J B : PTm 1}

/-- One evaluation matrix per seed suffices for the entire orbit. -/
theorem PeakTests.orbit (a : PeakTests M x p (PlaceRows.orbit U W S p.d) n q r X Q R J B)
    (t : PeriodicAction M x p S n) (A : PTm 2)
    (h : ∀ j, lt j q ∈ theory M x →
      PeakLayout M x (PlaceRows.orbit U W S p.d) n q (inst2 A j (var 0)) p.d r X (J*Q) (pred n) j) :
    let V := peakFamily p A X r
    SeedUnits M x p V q ∧ ∀ i j, lt i n ∈ theory M x → lt j q ∈ theory M x →
      SeedEnvelope M x (PlaceRows.orbit U W S p.d) n q p.d r X
        (peakConstant p J B * Q) i j (peakCell p S n q V i j) := by
  obtain ⟨units,bounds⟩ := a.family A h
  exact ⟨units,fun _ j hi hj => t.envelope hi hj (bounds j hj)⟩

#print axioms PeakTests.orbit

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
