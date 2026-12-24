import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMonomialSingle
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPeakGapBound

/-! # The action power at a single occupied cell -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1700000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory cellBox cellBox_at)
open RationalCyclicAction (power)
open RationalMatrixAlgebra (matEq matEq_trans matEq_of_eq matMul)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n : PTm 1}

/-- A seed in row i is acted on once for each subsequent row. -/
theorem PeriodicAction.peak_cell_power (t : PeriodicAction M x p S n) (V : PTm 2)
    {i j q : PTm 1} (hi : lt i n ∈ theory M x) (hj : lt j q ∈ theory M x) :
    matEq (peakCell p S n q V i j)
      (matMul (power S p.d (monus n (succ i))) (inst2 V j (var 0)) p.d p.d one)
      p.d one ∈ theory M x := by
  refine t.actionProduct_single (A := orbitRow V (cellBox i j))
    (z := orbitData p.E p.e p.d q (var 0)) hi (seed_identity p.E p.e p.d q (var 0)) ?_ ?_
  · ipra_derive [h := monomial_single t.source V i hj]
    exact matEq_trans (matEq_of_eq (orbitRow_at V (cellBox i j) p.E p.e p.d q i (var 0))) h
  intro k _ off
  have h := monomial_zero t.source V (A := cellBox i j) (i := k) (q := q) (z := var 0) (by
    intro l _
    rw [cellBox_at]
    ipra_derive [off]
    exact mul_eq_zero_of_left (eqb_of_ne off))
  ipra_derive [h]
  exact matEq_trans (matEq_of_eq (orbitRow_at V (cellBox i j) p.E p.e p.d q k (var 0))) h

#print axioms PeriodicAction.peak_cell_power

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
