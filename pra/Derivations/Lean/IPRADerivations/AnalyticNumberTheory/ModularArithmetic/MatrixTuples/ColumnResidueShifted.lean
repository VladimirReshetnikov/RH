import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnResidueExpansion
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalShiftedProductRows

/-! # Residue expansions of shifted product differences

Each tensor slot may use its own length and parameter for the list
of residue factors. The list must represent the same row at every
slot. This yields the row condition for a pair of shifted products. -/

set_option autoImplicit false
set_option maxHeartbeats 1640000
set_option maxRecDepth 31000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open RationalInnerInverse (inRows subst_inRows)
open RationalProjectedEnergy.Regular (leftSlotRows shiftedProduct shiftedRows)
open RationalTensorPower (slotRows tensorSlot subst_tensorSlot)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F V H : PTm 2}
  {q p m f B D k x A T A' T' a b i j : PTm n}

def residueAtSlot (F V H : PTm 2) (q m f B j D : PTm n) :=
  Fm.ex (residueExpansion F V H (Syn.shift q) (Syn.shift m) (Syn.shift f) (Syn.shift B)
    (Syn.shift j) one (fstT (var 0)) (sndT (var 0)) (Syn.shift D))

def residueSlots (F V H : PTm 2) (q m f B D : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶
    residueAtSlot F V H (Syn.shift q) (Syn.shift m) (Syn.shift f) (Syn.shift B) (var 0) (Syn.shift D))

ipra_subst residueAtSlot [Syn.shift_subst,Syn.subst_shift,subst_residueExpansion,subst_fstT,subst_sndT]
ipra_subst residueSlots [Syn.shift_subst,Syn.subst_shift,subst_residueAtSlot]

theorem residueAtSlot_intro (h : Γ ⊢[PRAAx] residueExpansion F V H q m f B j one k x D) :
    Γ ⊢[PRAAx] residueAtSlot F V H q m f B j D := by
  unfold residueAtSlot
  ipra_witness (pairT k x) using [subst_residueExpansion,subst_fstT,subst_sndT]
  ipra_rw [fst_pair k x,snd_pair k x] using [subst_residueExpansion]
  exact h

theorem residueAtSlot_rows (hj : Γ ⊢[PRAAx] lt j f) (hf : Γ ⊢[PRAAx] field q m)
    (hB : Γ ⊢[PRAAx] le one B) (h : Γ ⊢[PRAAx] residueAtSlot F V H q m f B j D) :
    let M := Tuple.total q m one
    let N := pw M f*B
    Γ ⊢[PRAAx] inRows (tensorSlot (radicalGram q m) M f B j) D N N one := by
  have hl := Common.one_le_mul _ _ (pw_one_le (Tuple.total_pos m one hf.andE₁) f) hB
  dsimp only
  unfold residueAtSlot at h
  ipra_rcases h as ⟨w⟩ with [hj,hf,hl] using [subst_field,subst_inRows,subst_tensorSlot,
    subst_radicalGram,Tuple.subst_total,subst_ap2]
  exact residueExpansion_rows hj hf hl w

theorem residueSlots_rows (hf : Γ ⊢[PRAAx] field q m) (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] residueSlots F V H q m f B D) :
    Γ ⊢[PRAAx] slotRows D (radicalGram q m) one (Tuple.total q m one) f B := by
  dsimp only [slotRows]
  ipra_enter [hj] with [hf,hB] using [subst_field,subst_inRows,subst_tensorSlot,
    subst_radicalGram,Tuple.subst_total,subst_ap2]
  exact residueAtSlot_rows hj hf hB (h.allOpen.wk.impE hj)

theorem shiftedRows_of_residueSlots (hf : Γ ⊢[PRAAx] field q m) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] residueSlots F V H q m f (Tuple.total p m f)
      (leftSlotRows q p m f (shiftedProduct q p m f a A T i j)
        (shiftedProduct q p m f b A' T' i j) one)) :
    Γ ⊢[PRAAx] shiftedRows q p m f (radicalGram q m) A T A' T' a b i j :=
  residueSlots_rows hf (Tuple.total_pos m f hp) h

#print axioms residueAtSlot_intro
#print axioms residueAtSlot_rows
#print axioms residueSlots_rows
#print axioms shiftedRows_of_residueSlots

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
