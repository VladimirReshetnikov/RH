import IPRADerivations.Combinatorics.WeightedTests.SpreadSchurProduct
import IPRADerivations.Core.Fubini
import IPRADerivations.Core.SumTactics

/-! # Summing Schur mass bounds for a finite mixture of grids

Exchange the order of the two finite sums. Each column can use its
own coefficient while retaining the common minor, index and dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 8800

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def nodes (A : PTm 2) : PTm 3 := inst2 A (var 1) (pairT (var 0) (var 2))

theorem nodes_at (A : PTm 2) (i w y : PTm n) :
    inst3 (nodes A) i w y = inst2 A w (pairT i y) := by
  change Syn.subst ![i,w,y] (nodes A) = _
  simp only [nodes,subst_inst2,subst_pairT,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

theorem node_row (A : PTm 2) (i L y : PTm n) :
    Γ ⊢[PRAAx] inst2 (oB (nodes A)) i (pairT L y) ≐ ap2 (sumF A) L (pairT i y) := by
  refine (oB_at _ _ _ _).eqTrans ?_
  apply sum_congr_bounded
  ipra_enter [_hw]
  rw [inst2_rowB,nodes_at]
  ipra_rw [fst_pair, snd_pair] using [subst_inst2]

theorem node_col (A : PTm 2) (i w y : PTm n) :
    Γ ⊢[PRAAx] inst2 (colB (nodes A)) i (pairT w y) ≐ inst2 A w (pairT i y) := by
  rw [inst2_colB,nodes_at]
  ipra_rw [fst_pair, snd_pair] using [subst_inst2]

def sliceBounds (A U : PTm 2) (N L y z M b j k f X d I : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶
    massBound (Syn.shift M) (Syn.shift b) (Syn.shift j) (Syn.shift k) (Syn.shift f)
      (Syn.shift X) (Syn.shift d) (inst2 U (var 0) (Syn.shift z)) (Syn.shift I)
      (ap2 (sumF (colB (nodes A))) (Syn.shift N) (pairT (var 0) (Syn.shift y))))

ipra_subst sliceBounds [Syn.subst_shift,Syn.shift_subst,subst_massBound]

theorem slices {A U : PTm 2} {N L y z M b j k f X d I : PTm n}
    (h : Γ ⊢[PRAAx] sliceBounds A U N L y z M b j k f X d I) :
    Γ ⊢[PRAAx] massBound M b j k f X d (ap2 (sumF U) L z) I
      (ap2 (sumF (oB (nodes A))) N (pairT L y)) := by
  unfold massBound
  ipra_rw [fubini (nodes A) N L y]
  ipra_sum_lin on L [hw]
  ipra_rw [pB_at]
  exact h.allOpen.wk.impE hw

#print axioms node_row
#print axioms node_col
#print axioms slices

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur
