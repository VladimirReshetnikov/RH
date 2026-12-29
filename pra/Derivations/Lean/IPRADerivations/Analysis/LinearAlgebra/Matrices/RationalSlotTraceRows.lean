import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSlotRowWitness
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSlotTraceComparison

/-! # A row-space criterion for comparing traces in marked slots

The test on the trace differences can be chosen independently of the
packet. It suffices to express the differences using rows of a fixed
matrix S in each slot and check that S kills the packet table. -/

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous (total subst_total)
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalCyclicAction (power subst_power)
open RationalMatrixAlgebra (matEq subst_matEq matMul subst_matMul)
open RationalMatrixAverages (traceColumn subst_traceColumn)
open RationalTensorPower (slotRows subst_slotRows killsSlots_of_slotRows)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f S C A B m r x y a : PTm n} {U V : PTm 2}

def slotTraceRowsAt (U V : PTm 2) (q p d f S A B m r x y j : PTm n) :=
  let N := total q p d f
  let X := traceColumn U N (power A m j) m x
  let Y := traceColumn V N (power B r j) r y
  slotRows (leftSlotRows q p d f X Y one) S one (Tuple.total q d one) f (Tuple.total p d f)

def slotTraceRows (U V : PTm 2) (q p d f S A B m r x y a : PTm n) :=
  Fm.all (le (var 0) (Syn.shift a) ⟶
    slotTraceRowsAt U V (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f) (Syn.shift S)
      (Syn.shift A) (Syn.shift B) (Syn.shift m) (Syn.shift r) (Syn.shift x) (Syn.shift y) (var 0))

ipra_subst slotTraceRowsAt [subst_slotRows,subst_leftSlotRows,subst_traceColumn,subst_total,
  subst_power,Tuple.subst_total]
ipra_subst slotTraceRows [Syn.subst_shift,Syn.shift_subst,subst_slotTraceRowsAt]

theorem slotTraces_of_rows (h : Γ ⊢[PRAAx] slotTraceRows U V q p d f S A B m r x y a)
    (e : let M := Tuple.total q d one
         Γ ⊢[PRAAx] matEq (matMul S C M M M) (zeroMat M M) M M) :
    Γ ⊢[PRAAx] slotTraces U V q p d f C A B m r x y a := by
  dsimp only [slotTraces]
  ipra_enter [hj] with [e] using [subst_slotTracesAt,subst_matEq,subst_matMul,subst_zeroMat,Tuple.subst_total]
  have r := h.allOpen.wk.impE hj
  unfold slotTraceRowsAt at r
  unfold slotTracesAt
  exact killsSlots_of_slotRows r e

#print axioms slotTraces_of_rows

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
