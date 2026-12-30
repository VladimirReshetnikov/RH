import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSlotRightProduct
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnRegularSlot
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCentralCharacter

/-! # Rotating the two factors in a marked trace

The left factor acts at the marked coordinate alone. Rotate
that factor to the right of the other action in the trace,
then use the right multiplication law at the same coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 1130000
set_option maxRecDepth 24700

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open RationalInvariantSubspace (action_mul)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace_congr_matEq matTrace_mul_cyclic trace_mul_cyclic_of_commute)
open RationalProjectedEnergy (preserves preserves_at)
open RationalProjectedEnergy.Regular (Span regular_action shiftedTrace)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f j r t i h X l : PTm n}

theorem shiftedTrace_rotate (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] lt j f)
    (hr : Γ ⊢[PRAAx] lt r (pw (Tuple.total q d one) j))
    (ht : Γ ⊢[PRAAx] lt t (pw (Tuple.total q d one) (monus f (succ j))*Tuple.total p d f))
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total q d one))
    (hh : Γ ⊢[PRAAx] lt h (Tuple.total q d one))
    (op : let N := Simultaneous.total q p d f
      Γ ⊢[PRAAx] preserves Span.columnActions X N (l*N) (RationalProjectedEnergy.Regular.data l N (Simultaneous.args q p d f))) :
    Γ ⊢[PRAAx] shiftedTrace q p d f l X (fixedIndex q p d f j r t (tupleMul q d i h)) ≐
      shiftedTrace q p d f l X (fixedIndex q p d f j r t (tupleMul q d h i)) := by
  have hm := Tuple.total_pos d one hq
  have ht' := Common.one_le_mul _ _ (pw_one_le hm (monus f (succ j))) (Tuple.total_pos d f hp)
  have axis := fixedIndex_lt hq hp hj (pw_one_le hm j) ht' hi
  have base := fixedIndex_lt hq hp hj hr ht hh
  have act := regular_action l d f hq hp
  have left := action_mul act axis base
  have right := action_mul act base axis
  ipra_rw [fixedIndex_mul hq hp hj hr ht hi hh] at left using [subst_matEq,subst_inst2]
  ipra_rw [fixedIndex_mul_right hq hp hj hr ht hh hi] at right using [subst_matEq,subst_inst2]
  let k := l*Simultaneous.total q p d f
  have comm := preserves_at op axis
  exact ipra_chain [matTrace_congr_matEq (matMul_congr_left X k k k left),
    matTrace_mul_cyclic _ X k k,trace_mul_cyclic_of_commute _ comm,matTrace_mul_cyclic X _ k k,
    ← matTrace_congr_matEq (matMul_congr_left X k k k right)]

#print axioms shiftedTrace_rotate

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
