import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPointSections
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalShiftedProductRows

/-! # A shifted row criterion from local point presentations

One list of pieces is required per section, with no uniform bound
on its length across different sections. A shifted product comparison
can therefore use the local inverse-residue trace calculation at
each choice of the other coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 1120000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open RationalInnerInverse (subst_inRows)
open RationalProjectedEnergy.Regular (shiftedRows shiftedProduct leftSlotRows)
open RationalTensorPower (slotRows subst_tensorSlot)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F V H : PTm 2}
  {q p d f B D A T A' T' a b i j : PTm n}

def pointSlots (F V H : PTm 2) (q d f B D : PTm n) :=
  let M := Tuple.total (Syn.shift q) (Syn.shift d) one
  Fm.all (lt (var 0) (Syn.shift f) ⟶
    pointSections F V H (Syn.shift q) (Syn.shift d) (pw M (var 0))
      (pw M (monus (Syn.shift f) (succ (var 0)))*Syn.shift B) (Syn.shift D))

ipra_subst pointSlots [Syn.shift_subst,Syn.subst_shift,subst_pointSections,Tuple.subst_total,
  subst_ap2,PTm.subst_monus]

theorem pointSlots_rows (hf : Γ ⊢[PRAAx] field q d) (h : Γ ⊢[PRAAx] pointSlots F V H q d f B D) :
    Γ ⊢[PRAAx] slotRows D (radicalGram q d) one (Tuple.total q d one) f B := by
  dsimp only [slotRows]
  ipra_enter [hj] with [hf] using [subst_field,subst_inRows,subst_tensorSlot,
    subst_radicalGram,Tuple.subst_total,subst_ap2]
  exact pointSections_slot hf hj (h.allOpen.wk.impE hj)

theorem shiftedRows_of_pointSlots (hf : Γ ⊢[PRAAx] field q d)
    (h : Γ ⊢[PRAAx] pointSlots F V H q d f (Tuple.total p d f)
      (leftSlotRows q p d f (shiftedProduct q p d f a A T i j)
        (shiftedProduct q p d f b A' T' i j) one)) :
    Γ ⊢[PRAAx] shiftedRows q p d f (radicalGram q d) A T A' T' a b i j :=
  pointSlots_rows hf h

#print axioms pointSlots_rows
#print axioms shiftedRows_of_pointSlots

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
