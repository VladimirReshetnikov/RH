import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSlotKernelTest
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTracePrecision

/-! # From scalar comparisons to all tensor slots

At each slot choose the coefficients afresh for each prefix and
suffix. The two sides of the same comparison share those coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 35100

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open RationalInnerInverse (subst_inRows)
open RationalProjectedEnergy.Regular (shiftedColumn subst_shiftedColumn leftSlotRows subst_leftSlotRows)
open RationalTensorPower (slotRows sectionRows sectionRowsAt subst_tensorSlot subst_slotSection
  tensorSlot_rows_of_sections)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f l s X Y j r t i : PTm n}

def compareSuffixes (q p d f l s X Y j r : PTm n) :=
  let M := Tuple.total (Syn.shift q) (Syn.shift d) one
  let B := Tuple.total (Syn.shift p) (Syn.shift d) (Syn.shift f)
  Fm.all (lt (var 0) (pw M (monus (Syn.shift f) (succ (Syn.shift j)))*B) ⟶
    slotComparison (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
      (Syn.shift l) (Syn.shift s) (Syn.shift X) (Syn.shift Y) (Syn.shift j) (Syn.shift r) (var 0))

def compareSections (q p d f l s X Y j : PTm n) :=
  let M := Tuple.total (Syn.shift q) (Syn.shift d) one
  Fm.all (lt (var 0) (pw M (Syn.shift j)) ⟶
    compareSuffixes (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
      (Syn.shift l) (Syn.shift s) (Syn.shift X) (Syn.shift Y) (Syn.shift j) (var 0))

def compareSlots (q p d f l s X Y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶
    compareSections (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
      (Syn.shift l) (Syn.shift s) (Syn.shift X) (Syn.shift Y) (var 0))

ipra_subst compareSuffixes [Syn.shift_subst,Syn.subst_shift,Tuple.subst_total,subst_ap2,
  PTm.subst_monus,subst_slotComparison]
ipra_subst compareSections [Syn.shift_subst,Syn.subst_shift,Tuple.subst_total,subst_ap2,subst_compareSuffixes]
ipra_subst compareSlots [Syn.shift_subst,Syn.subst_shift,subst_compareSections]

theorem compareSlots_at (h : Γ ⊢[PRAAx] compareSlots q p d f l s X Y)
    (hj : Γ ⊢[PRAAx] lt j f)
    (hr : Γ ⊢[PRAAx] lt r (pw (Tuple.total q d one) j))
    (ht : Γ ⊢[PRAAx] lt t (pw (Tuple.total q d one) (monus f (succ j))*Tuple.total p d f)) :
    Γ ⊢[PRAAx] slotComparison q p d f l s X Y j r t := by
  ipra_elim h at j with [hj] using [compareSlots,subst_compareSections]
    at r with [hr] using [compareSections,Tuple.subst_total,subst_ap2,subst_compareSuffixes]
    at t with [ht] using [compareSuffixes,Tuple.subst_total,subst_ap2,PTm.subst_monus,subst_slotComparison]

theorem compareSlots_rows (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] compareSlots q p d f l s X Y) :
    let D := leftSlotRows q p d f (shiftedColumn q p d f l X) (shiftedColumn q p d f s Y) one
    Γ ⊢[PRAAx] slotRows D (radicalGram q d) one (Tuple.total q d one) f (Tuple.total p d f) := by
  dsimp only [slotRows]
  ipra_enter [hj] with [hq,hp,h] using [subst_inRows,subst_leftSlotRows,subst_shiftedColumn,
    subst_radicalGram,Tuple.subst_total,subst_ap2,subst_tensorSlot,subst_compareSlots]
  apply tensorSlot_rows_of_sections hj
  unfold sectionRows sectionRowsAt
  ipra_enter [hr,ht] with [hq,hp,hj,h] using [subst_compareSlots,subst_inRows,subst_radicalGram,
    subst_leftSlotRows,subst_shiftedColumn,subst_slotSection,Tuple.subst_total,subst_ap2,PTm.subst_monus]
  exact slotComparison_rows hq hp hj hr ht (compareSlots_at h hj hr ht)

#print axioms compareSlots_at
#print axioms compareSlots_rows

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
