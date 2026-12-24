import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFixedOrbitTables
import IPRADerivations.Foundations.GeneratedModels.BoxColumnDifference
import IPRADerivations.Core.PredecessorBounds

/-! # Constant exponent differences in a fixed orbit ratio -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1650000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory rotateBox_at box_column_difference)
open RationalMatrixAlgebra (matEq)
open RationalStarAlgebraTraceForm (algMul)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {V : PTm 2} {S n q v : PTm 1}
variable {A B : PTm 3}

/-- The signed exponent difference in each column is independent of the row.
This also applies to fixed ratios represented by tables of unequal weight. -/
theorem OrbitGapBound.fixed_difference {H : PTm 2} (b : OrbitGapBound M x p S n q V H)
    (t : PeriodicAction M x p S n) (a : FixedUnit M x p S v)
    (hp : matEq (orbitMonomial V A p.E p.e S p.d q n (var 0))
      (algMul p.E p.d v (orbitMonomial V B p.E p.e S p.d q n (var 0))) p.d one ∈ theory M x)
    (i j : PTm 1) (hi : lt i n ∈ theory M x) (hj : lt j q ∈ theory M x) :
    (inst3 A i j (var 0) + inst3 B zero j (var 0) ≐
      inst3 B i j (var 0) + inst3 A zero j (var 0)) ∈ theory M x := by
  apply box_column_difference
  intro r hr
  have hrn := ipra_fact [hr,hi] => lt_of_lt_of_le hr (le_of_lt hi)
  have small := ipra_fact [hr,hi] => lt_of_lt_of_le hr (Common.le_pred_of_lt hi)
  ipra_derive [eq := b.fixed_cross t a hp r j hrn hj,ra := rotateBox_at A j small,
    rb := rotateBox_at B j small]
  exact ipra_chain [← congrAdd (.eqRefl _) rb,eq,congrAdd (.eqRefl _) ra]

#print axioms OrbitGapBound.fixed_difference

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
