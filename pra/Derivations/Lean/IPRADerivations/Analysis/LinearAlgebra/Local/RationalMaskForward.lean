import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMaskMaps
import IPRADerivations.Foundations.FiniteSetExponential

/-! # Sending a matching row to a retained class block

The size threshold permits shrinking the word grid. The
class rank and the resized word recover the original index. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassMask

open_ipra
open LeanProofs.IPRA.Foundations
open FilteredEnumeration (rank)
open FilteredEnumerationCode (subst_sel)
open FiniteSetExponential (pair_lt)

variable {Γ : List (Fm PTm 1)} {u : ClassMask} {v t a k r z : PTm 1}

theorem forward (ord : Γ ⊢[PRAAx] orderData u.E u.e u.d u.D)
    (hr : Γ ⊢[PRAAx] lt r (rowTotal u.E u.e u.d u.D v v))
    (hit : Γ ⊢[PRAAx] inst2 (u.test v t) r (var 0) ≐ one) :
    let z := inst2 (u.project v t) r (var 0)
    Γ ⊢[PRAAx] lt z (u.count * wordLimit u.e u.d u.D t) ⋏
      (inst2 (u.cells t) z (var 0) ≐ one) ⋏ (inst2 (u.restore v t) z (var 0) ≐ r) := by
  let a := indexClass u.E u.e u.d u.D v r
  let k := indexWord u.E u.e u.d u.D v r
  let l := resizeWord u.E u.e u.d u.D (classBasis u.d u.D a) v t k
  ipra_rcases index_entry hr as ⟨on,size,back⟩
  ipra_rcases (test_iff u v t r).iffMp hit as ⟨matchLabel,fit⟩
  have active := ((classRow_iff _ _ _ _ _ _ _).iffMp on).andE₁
  ipra_rcases position_spec ord active matchLabel as ⟨inside,recover⟩
  have small := le_congr size (.eqRefl _) fit
  ipra_rcases class_resize ord on small as ⟨row,_,undo⟩
  have word := (classRow_bounds ord row).andE₂.andE₁
  have pos := Common.pos_of_one_le (lt_of_le_of_lt (zero_le l) word)
  ipra_rcases BlockSum.qr_block (i := u.position a) pos word as ⟨left,right⟩
  have read : Γ ⊢[PRAAx] u.address (quo (u.position a * wordLimit u.e u.d u.D t + l)
      (wordLimit u.e u.d u.D t)) ≐ a := by
    unfold address
    ipra_rw [left] using [subst_sel]
    exact recover
  rw [project_at]
  refine .andI (pair_lt inside word) (.andI ?_ ?_)
  · rw [cells_at]
    ipra_rw [read,right] using [subst_classRow]
    exact row
  · rw [restore_at]
    dsimp only
    ipra_rw [read,right,undo] using [subst_rowIndex,subst_resizeWord,subst_classBasis]
    exact back

#print axioms forward

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassMask
