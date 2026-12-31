import IPRADerivations.Core.QuaternaryTerms
import IPRADerivations.Foundations.LabelRows

/-! # Tables of lists read through a common label program

At row h and column j, the program uses the parameter in L[j].
Each label G(t,h,L[j],y) reads one row of A[j]. Neither the number
of labels nor the program changes from cell to cell. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Foundations.Table

open_ipra
open MasterCertificate (entry subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def gridLabels (G : PTm 4) : PTm 2 :=
  inst4 G (var 0) (fstT (fstT (var 1))) (sndT (fstT (var 1))) (sndT (var 1))

theorem grid_labels_at (G : PTm 4) (t h s y : PTm n) :
    Γ ⊢[PRAAx] inst2 (gridLabels G) t (pairT (pairT h s) y) ≐ inst4 G t h s y := by
  ipra_eval! [gridLabels,subst_inst4]

def gridBody (G : PTm 4) : PTm 3 :=
  let a := fstT (var 2)
  let b := sndT (var 2)
  let s := entry (fstT a) (var 1)
  labelRows (gridLabels G) (fstT b) (pairT (pairT (var 0) s) (sndT b)) (entry (sndT a) (var 1))

def labelGrid (G : PTm 4) (L A u k N y : PTm n) :=
  table (gridBody G) u k (pairT (pairT L A) (pairT N y))

ipra_subst labelGrid [subst_table]

theorem label_grid_at {u k h j : PTm n} (G : PTm 4) (L A N y : PTm n)
    (hh : Γ ⊢[PRAAx] lt h u) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (labelGrid G L A u k N y) h j ≐
      labelRows (gridLabels G) N (pairT (pairT h (entry L j)) y) (entry A j) := by
  refine (table_lookup (gridBody G) u k (pairT (pairT L A) (pairT N y)) h j hh hj).eqTrans ?_
  ipra_eval! [gridBody,subst_entry,subst_labelRows]

#print axioms grid_labels_at
#print axioms label_grid_at

end LeanProofs.IPRA.Foundations.Table
