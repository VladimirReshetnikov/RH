import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTraceApproximation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSlotSectionRows

/-! # Exact slot membership from approximate shifted traces

Choose one finite approximation at each pair of outside indices.
All these section tests imply an exact row factorization at the slot
by applying the inner inverse of the same radical Gram matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 1310000
set_option maxRecDepth 25400

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open RationalInnerInverse (inRows subst_inRows)
open RationalProjectedEnergy.Regular (shiftedColumn subst_shiftedColumn leftSlotRows subst_leftSlotRows)
open RationalTensorPower (tensorSlot sectionRows sectionRowsAt subst_slotSection tensorSlot_rows_of_sections)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F V H : PTm 2}
  {q p d f l s X Y j r t : PTm n}

def traceSuffixes (F V H : PTm 2) (q p d f l s X Y j r : PTm n) :=
  let M := Tuple.total (Syn.shift q) (Syn.shift d) one
  let B := Tuple.total (Syn.shift p) (Syn.shift d) (Syn.shift f)
  Fm.all (lt (var 0) (pw M (monus (Syn.shift f) (succ (Syn.shift j)))*B) ⟶
    traceApproximation F V H (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
      (Syn.shift l) (Syn.shift s) (Syn.shift X) (Syn.shift Y) (Syn.shift j) (Syn.shift r) (var 0))

def traceSections (F V H : PTm 2) (q p d f l s X Y j : PTm n) :=
  let M := Tuple.total (Syn.shift q) (Syn.shift d) one
  Fm.all (lt (var 0) (pw M (Syn.shift j)) ⟶
    traceSuffixes F V H (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
      (Syn.shift l) (Syn.shift s) (Syn.shift X) (Syn.shift Y) (Syn.shift j) (var 0))

ipra_subst traceSuffixes [Syn.shift_subst,Syn.subst_shift,Tuple.subst_total,subst_ap2,
  PTm.subst_monus,subst_traceApproximation]
ipra_subst traceSections [Syn.shift_subst,Syn.subst_shift,Tuple.subst_total,subst_ap2,subst_traceSuffixes]

theorem traceSections_at (h : Γ ⊢[PRAAx] traceSections F V H q p d f l s X Y j)
    (hr : Γ ⊢[PRAAx] lt r (pw (Tuple.total q d one) j))
    (ht : Γ ⊢[PRAAx] lt t (pw (Tuple.total q d one) (monus f (succ j))*Tuple.total p d f)) :
    Γ ⊢[PRAAx] traceApproximation F V H q p d f l s X Y j r t := by
  ipra_elim h at r with [hr] using [traceSections,Tuple.subst_total,subst_ap2,subst_traceSuffixes]
    at t with [ht] using [traceSuffixes,Tuple.subst_total,subst_ap2,PTm.subst_monus,subst_traceApproximation]

theorem traceSections_slot (hf : Γ ⊢[PRAAx] field q d) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] lt j f) (h : Γ ⊢[PRAAx] traceSections F V H q p d f l s X Y j) :
    let M := Tuple.total q d one
    let B := Tuple.total p d f
    let N := pw M f*B
    let D := leftSlotRows q p d f (shiftedColumn q p d f l X) (shiftedColumn q p d f s Y) one
    Γ ⊢[PRAAx] inRows (tensorSlot (radicalGram q d) M f B j) D N N one := by
  dsimp only
  apply tensorSlot_rows_of_sections hj
  unfold sectionRows sectionRowsAt
  ipra_enter [hr,ht] with [hf,hp,hj,h] using [subst_field,subst_traceSections,subst_inRows,
    subst_radicalGram,subst_leftSlotRows,subst_shiftedColumn,subst_slotSection,Tuple.subst_total,
    subst_ap2,PTm.subst_monus]
  exact traceApproximation_rows hf hp hj hr ht (traceSections_at h hr ht)

#print axioms traceSections_at
#print axioms traceSections_slot

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
