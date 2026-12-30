import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSlotCharacter
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnResidueAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTupleClassDiagonals
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTupleDualPreservation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNormalizedDiagonal
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTranspose
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAverageComparison

/-! # The normalized tuple test for a marked slot

A trace on the regular representation restricts to a class function
in the marked coordinate. Its table of translates has constant diagonal
after each translation. Scaling by the reciprocal of the tuple count
therefore recovers each trace exactly. -/

set_option autoImplicit false
set_option maxHeartbeats 1530000
set_option maxRecDepth 26300

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open GaussianRationalRowIndependence (transpose subst_transpose)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalDivision (reciprocal subst_reciprocal)
open RationalMatrixAlgebra (matMul_congr_right subst_matMul)
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalMatrixTraceAndProjectors (subst_constantDiagonal matTrace_congr_matEq
  trace_normalized_diagonal)
open RationalMatrixTranspose (transpose_transpose)
open RationalProjectedEnergy (preserves)
open RationalProjectedEnergy.Regular (Span shiftedTrace)
open RationalTranslatedRank (tupleTable subst_tupleTable tupleAction tuple_diagonals
  tuple_preserves_scaled_transpose)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f j r t l X i : PTm n}

def slotTest (q p d f j r t l X : PTm n) :=
  let D := Tuple.total q d one
  let B := tupleTable slotCharacter q d one (slotArgs q p d f j r t l X)
  transpose (scaleMat (reciprocal (natCode D)) B D D) D D

ipra_subst slotTest [subst_transpose,subst_scaleMat,subst_reciprocal,subst_natCode,
  subst_tupleTable,subst_slotArgs,Tuple.subst_total]

theorem slotTest.preserves (p d f j r t l X : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    let D := Tuple.total q d one
    Γ ⊢[PRAAx] preserves tupleAction (slotTest q p d f j r t l X) D D (pairT D (Tuple.args q d one)) :=
  tuple_preserves_scaled_transpose slotCharacter d one _ _ hq

theorem slotTest.trace (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] lt j f)
    (hr : Γ ⊢[PRAAx] lt r (pw (Tuple.total q d one) j))
    (ht : Γ ⊢[PRAAx] lt t (pw (Tuple.total q d one) (monus f (succ j))*Tuple.total p d f))
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total q d one))
    (op : let N := Simultaneous.total q p d f
      Γ ⊢[PRAAx] RationalProjectedEnergy.preserves Span.columnActions X N (l*N) (RationalProjectedEnergy.Regular.data l N (Simultaneous.args q p d f))) :
    let D := Tuple.total q d one
    Γ ⊢[PRAAx] RationalMatrixAverages.test (tupleOperator q d i)
      (transpose (slotTest q p d f j r t l X) D D) D ≐
      shiftedTrace q p d f l X (fixedIndex q p d f j r t i) := by
  intro D
  have tr := tuple_diagonals hq (slotCharacter_central hq hp hj hr ht op)
  ipra_specialize tr at i as diag with [hi] using [RationalCyclicAction.translatedDiagonals,
    subst_constantDiagonal,subst_inst2,subst_matMul]
  ipra_rw [slotCharacter_at] at diag using [subst_constantDiagonal]
  unfold shiftedTrace at diag
  have hn := trace_normalized_diagonal (Tuple.total_pos d one hq) diag
  exact ipra_chain [matTrace_congr_matEq (matMul_congr_right (tupleOperator q d i) D D D
    (transpose_transpose _ D D)), hn]

#print axioms slotTest.preserves
#print axioms slotTest.trace

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
