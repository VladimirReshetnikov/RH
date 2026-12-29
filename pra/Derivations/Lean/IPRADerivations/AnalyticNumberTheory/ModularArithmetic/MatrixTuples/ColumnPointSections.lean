import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPointPresentation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSlotSectionRows

/-! # Independent point presentations on tensor sections

The list of pieces is allowed to depend on both outside indices.
Only the varying coordinate must use the same list throughout.
Each section then lies in the local row space, so one inner inverse
gives a factorization of the full row at the chosen slot. -/

set_option autoImplicit false
set_option maxHeartbeats 1020000
set_option maxRecDepth 24100

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open RationalInnerInverse (inRows subst_inRows)
open RationalTensorPower

variable {n : ℕ} {Γ : List (Fm PTm n)} {F V H : PTm 2} {q d a b D r t f j B : PTm n}

def pointSectionsAt (F V H : PTm 2) (q d a b D r : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift b) ⟶
    pointPresentation F V H (Syn.shift q) (Syn.shift d)
      (slotSection (Syn.shift D) one (Syn.shift a) (Tuple.total (Syn.shift q) (Syn.shift d) one)
        (Syn.shift b) (Syn.shift r) (var 0)))

def pointSections (F V H : PTm 2) (q d a b D : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift a) ⟶
    pointSectionsAt F V H (Syn.shift q) (Syn.shift d) (Syn.shift a) (Syn.shift b) (Syn.shift D) (var 0))

ipra_subst pointSectionsAt [Syn.shift_subst,Syn.subst_shift,subst_pointPresentation,
  subst_slotSection,Tuple.subst_total]
ipra_subst pointSections [Syn.shift_subst,Syn.subst_shift,subst_pointSectionsAt]

theorem pointSections_at (h : Γ ⊢[PRAAx] pointSections F V H q d a b D)
    (hr : Γ ⊢[PRAAx] lt r a) (ht : Γ ⊢[PRAAx] lt t b) :
    Γ ⊢[PRAAx] pointPresentation F V H q d (slotSection D one a (Tuple.total q d one) b r t) := by
  ipra_elim h at r with [hr] using [pointSections,subst_pointSectionsAt]
    at t with [ht] using [pointSectionsAt,subst_pointPresentation,subst_slotSection,Tuple.subst_total]

theorem pointSections_rows (hf : Γ ⊢[PRAAx] field q d)
    (h : Γ ⊢[PRAAx] pointSections F V H q d a b D) :
    Γ ⊢[PRAAx] sectionRows (radicalGram q d) D one a (Tuple.total q d one) b := by
  unfold sectionRows sectionRowsAt
  ipra_enter [hr,ht] with [hf,h] using [subst_field,subst_pointSections,subst_inRows,
    subst_radicalGram,subst_slotSection,Tuple.subst_total]
  exact pointPresentation_rows hf (pointSections_at h hr ht)

theorem pointSections_slot (hf : Γ ⊢[PRAAx] field q d) (hj : Γ ⊢[PRAAx] lt j f)
    (h : let M := Tuple.total q d one
      Γ ⊢[PRAAx] pointSections F V H q d (pw M j) (pw M (monus f (succ j))*B) D) :
    let M := Tuple.total q d one
    let N := pw M f*B
    Γ ⊢[PRAAx] inRows (tensorSlot (radicalGram q d) M f B j) D N N one :=
  tensorSlot_rows_of_sections hj (pointSections_rows hf h)

#print axioms pointSections_at
#print axioms pointSections_rows
#print axioms pointSections_slot

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
