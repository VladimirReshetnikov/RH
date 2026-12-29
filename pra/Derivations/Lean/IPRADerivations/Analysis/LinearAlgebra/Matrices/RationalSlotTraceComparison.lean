import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSlotImage
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSlotSpan
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowSpanDeterminant

/-! # From comparisons at one marked place to comparisons of powers

For each power, form the column of differences of the ordinary traces.
Reorder this column as a row and test one marked place at a time. These
tests give row-span witnesses for the tensor product of the complements. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous (total subst_total)
open RationalCyclicAction (power subst_power)
open RationalMatrixAlgebra (sameModuloRows_intro subst_sameModuloRows)
open RationalMatrixAverages (traceColumn subst_traceColumn traceDifferenceRows)
open RationalTensorPower (killsSlots subst_killsSlots killsSlots_span span subst_span)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f C A B m r x y a : PTm n} {U V : PTm 2}

def slotTracesAt (U V : PTm 2) (q p d f C A B m r x y j : PTm n) :=
  let N := total q p d f
  let X := traceColumn U N (power A m j) m x
  let Y := traceColumn V N (power B r j) r y
  killsSlots (leftSlotRows q p d f X Y one) C one (Tuple.total q d one) f (Tuple.total p d f)

def slotTraces (U V : PTm 2) (q p d f C A B m r x y a : PTm n) :=
  Fm.all (le (var 0) (Syn.shift a) ⟶
    slotTracesAt U V (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f) (Syn.shift C)
      (Syn.shift A) (Syn.shift B) (Syn.shift m) (Syn.shift r) (Syn.shift x) (Syn.shift y) (var 0))

ipra_subst slotTracesAt [subst_killsSlots,subst_leftSlotRows,subst_traceColumn,subst_total,
  subst_power,Tuple.subst_total]
ipra_subst slotTraces [Syn.subst_shift,Syn.shift_subst,subst_slotTracesAt]

/-- Comparing a generating family suffices to compare its entire projected image. -/
theorem slotTraces_span (h : Γ ⊢[PRAAx] slotTraces U V q p d f C A B m r x y a) :
    let M := Tuple.total q d one
    Γ ⊢[PRAAx] slotTraces U V q p d f (span C M M) A B m r x y a := by
  dsimp only [slotTraces] at h ⊢
  ipra_enter [hj] using [subst_slotTracesAt,subst_span,Tuple.subst_total]
  have v := h.allOpen.wk.impE hj
  unfold slotTracesAt at v ⊢
  exact killsSlots_span v

theorem rows_of_slotTraces (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] slotTraces U V q p d f C A B m r x y a) :
    let N := total q p d f
    let S := liftLeftTest q p d f (complementTest q d f C)
    Γ ⊢[PRAAx] traceDifferenceRows U V N A B m r x y S N a := by
  dsimp only [traceDifferenceRows]
  unfold slotTraces at h
  ipra_enter [hj] with [hq,hp] using [subst_sameModuloRows,subst_traceColumn,subst_power,
    subst_total,subst_liftLeftTest,subst_complementTest]
  have v := h.allOpen.wk.impE hj
  unfold slotTracesAt at v
  exact sameModuloRows_intro (differByRows_of_killsSlots hq hp v)

#print axioms slotTraces_span
#print axioms rows_of_slotTraces

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
