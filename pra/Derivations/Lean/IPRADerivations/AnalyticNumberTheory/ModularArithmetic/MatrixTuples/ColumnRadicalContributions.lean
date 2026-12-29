import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnRadicalTestRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSlotRowSums

/-! # Sums of contributions from different proper radicals

Each term Fᵢ has its own width bᵢ and translate gᵢ. The matrices
of coefficients in the other tensor coordinates may vary freely.
The sum belongs to the row space of the same test at that slot. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open LeanProofs.IPRA.Analysis
open RationalGreedySubspaceSelection (matSum)
open RationalInnerInverse (inRows subst_inRows)
open RationalMatrixAlgebra (matEq)
open RationalTensorPower (tensorSlot subst_tensorSlot slotPieces slot_of_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d f B j l k x D : PTm n} {F b g : PTm 2}

private def translateAt (b g : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let x := sndT (var 1)
  radicalTranslate (fstT a) (sndT a) (inst2 b (var 0) x) (inst2 g (var 0) x)

private theorem translateAt_eq (b g : PTm 2) (p d i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (translateAt b g) i (pairT (pairT p d) x) ≐
      radicalTranslate p d (inst2 b i x) (inst2 g i x) := by
  ipra_eval! [translateAt,subst_radicalTranslate,subst_inst2]

def radicalContributions (F b g : PTm 2) (p d f B j l k x : PTm n) :=
  let m := Tuple.total (Syn.shift p) (Syn.shift d) one
  let N := pw m (Syn.shift f)*Syn.shift B
  Fm.all (lt (var 0) (Syn.shift k) ⟶
    let a := inst2 b (var 0) (Syn.shift x)
    let z := inst2 g (var 0) (Syn.shift x)
    let R := radicalTranslate (Syn.shift p) (Syn.shift d) a z
    le one a ⋏ lt a (Syn.shift d) ⋏ lt z m ⋏
      inRows (tensorSlot R m (Syn.shift f) (Syn.shift B) (Syn.shift j))
        (inst2 F (var 0) (Syn.shift x)) N N (Syn.shift l))

ipra_subst radicalContributions [Syn.shift_subst,Syn.subst_shift,Tuple.subst_total,subst_inst2,
  subst_radicalTranslate,subst_inRows,subst_tensorSlot,subst_ap2]

private theorem radical_pieces (h : Γ ⊢[PRAAx] radicalContributions F b g p d f B j l k x) :
    Γ ⊢[PRAAx] slotPieces F (translateAt b g) (radicalGram p d) (Tuple.total p d one)
      f B j l k x (pairT (pairT p d) x) := by
  dsimp only [slotPieces]
  ipra_enter [hi] using [subst_inst2,subst_inRows,subst_tensorSlot,subst_ap2,subst_radicalGram,
    Tuple.subst_total,subst_pairT]
  ipra_rw [translateAt_eq] using [subst_inRows,subst_tensorSlot]
  have v := h.allOpen.wk.impE hi
  ipra_rcases v as ⟨lo,up,hg,rows⟩
  exact .andI (radicalTranslate_rows lo up hg) rows

theorem rows_of_radical_contributions (hj : Γ ⊢[PRAAx] lt j f)
    (hl : Γ ⊢[PRAAx] le l (pw (Tuple.total p d one) f*B))
    (h : Γ ⊢[PRAAx] radicalContributions F b g p d f B j l k x)
    (e : let N := pw (Tuple.total p d one) f*B
         Γ ⊢[PRAAx] matEq D (matSum F k x N) l N) :
    let m := Tuple.total p d one
    let N := pw m f*B
    Γ ⊢[PRAAx] inRows (tensorSlot (radicalGram p d) m f B j) D N N l :=
  slot_of_sum hj hl (radical_pieces h) e

#print axioms translateAt_eq
#print axioms rows_of_radical_contributions

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
