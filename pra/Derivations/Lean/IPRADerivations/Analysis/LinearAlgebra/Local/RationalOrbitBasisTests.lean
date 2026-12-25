import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitRows
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalShiftedTest

/-! # Extending the seed tests to all places in the orbit -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n q Q J B : PTm 1}

/-- Only the rows at the original places need to be tested. Their
translates have a common height bound computed from the action. -/
theorem PeriodicAction.orbit_tests (t : PeriodicAction M x p S n) (U V : PTm 2)
    (base : ∀ j, lt j q ∈ theory M x →
      GaussianRowTest M x p (inst2 U j (var 0)) (inst2 V j (var 0)) Q (J*Q) (Q*B)) :
    let T := p.d * orbitHeightBound S p.d n
    (PlaceRows.orbit U V S p.d).tests M x p n q Q
      (two*J*T*Q) (Q*(two*B*T*T)) := by
  intro T i j hi hj
  rw [PlaceRows.orbit_real,PlaceRows.orbit_imag]
  exact (base j hj).shift t hi

#print axioms PeriodicAction.orbit_tests

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
