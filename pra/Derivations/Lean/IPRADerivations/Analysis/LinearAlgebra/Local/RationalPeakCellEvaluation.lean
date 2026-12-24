import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPeakCellPower
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitEvaluation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPeakEnvelope
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.CyclicLastIndex

/-! # Translating the evaluation of an individual cell -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (toLast)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n q i j r X L : PTm 1}
variable {U W V : PTm 2}

/-- An evaluation of a translated seed is exactly an evaluation of
the original seed. The indexing includes the last row when i=n-1. -/
theorem PeriodicAction.peak_size (t : PeriodicAction M x p S n) (U W V : PTm 2)
    (k l : PTm 1) (hi : lt i n ∈ theory M x) (hj : lt j q ∈ theory M x) :
    let g := PlaceRows.orbit U W S p.d
    (g.size p.d k l (peakCell p S n q V i j) ≐
      g.size p.d (toLast n i k) l (inst2 V j (var 0))) ∈ theory M x := by
  intro g
  have eq := t.orbit_evaluate U W k l (t.peak_cell_power V hi hj)
  exact ipra_fact [eq] => GaussianL1.norm1_equal (GaussianRootAlgebra.equal_of_code eq)

#print axioms PeriodicAction.peak_size

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
