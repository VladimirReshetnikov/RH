import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnApproximateSections
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalShiftedProductRows

/-! # Finite trace precision suffices for the shifted row test

At each slot and choice of the remaining coordinates, approximate
the actual difference of traces once at the computed precision.
This implies the exact row condition used to compare power tests.
Neither a common level nor a rate of convergence is assumed. -/

set_option autoImplicit false
set_option maxHeartbeats 1310000
set_option maxRecDepth 24400

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open RationalCyclicAction (power)
open RationalInnerInverse (subst_inRows)
open RationalMatrixAlgebra (matMul)
open RationalProjectedEnergy.Regular (shiftedColumn subst_shiftedColumn leftSlotRows subst_leftSlotRows shiftedRows)
open RationalTensorPower (slotRows subst_tensorSlot)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F V H : PTm 2}
  {q p d f l s X Y A T A' T' i j : PTm n}

def traceSlots (F V H : PTm 2) (q p d f l s X Y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶
    traceSections F V H (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
      (Syn.shift l) (Syn.shift s) (Syn.shift X) (Syn.shift Y) (var 0))

ipra_subst traceSlots [Syn.shift_subst,Syn.subst_shift,subst_traceSections]

theorem traceSlots_rows (hf : Γ ⊢[PRAAx] field q d) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] traceSlots F V H q p d f l s X Y) :
    let D := leftSlotRows q p d f (shiftedColumn q p d f l X) (shiftedColumn q p d f s Y) one
    Γ ⊢[PRAAx] slotRows D (radicalGram q d) one (Tuple.total q d one) f (Tuple.total p d f) := by
  dsimp only [slotRows]
  ipra_enter [hj] with [hf,hp] using [subst_field,subst_inRows,subst_leftSlotRows,subst_shiftedColumn,
    subst_radicalGram,Tuple.subst_total,subst_ap2,subst_tensorSlot]
  exact traceSections_slot hf hp hj (h.allOpen.wk.impE hj)

theorem shiftedRows_of_traceApproximations (hf : Γ ⊢[PRAAx] field q d) (hp : Γ ⊢[PRAAx] le two p)
    (h : let N := Simultaneous.total q p d f
      let a := l*N
      let b := s*N
      Γ ⊢[PRAAx] traceSlots F V H q p d f l s
        (matMul (power A a i) (power T a (succ j)) a a a)
        (matMul (power A' b i) (power T' b (succ j)) b b b)) :
    Γ ⊢[PRAAx] shiftedRows q p d f (radicalGram q d) A T A' T' l s i j :=
  traceSlots_rows hf hp h

#print axioms traceSlots_rows
#print axioms shiftedRows_of_traceApproximations

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
