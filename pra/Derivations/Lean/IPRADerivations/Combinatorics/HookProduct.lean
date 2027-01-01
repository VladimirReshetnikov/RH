import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.ProdLemmas
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Core.SumOrder

/-! # Hook products by column multiplicity

A partition has `f(i,x)` columns of height `i+1`. Number equal-height
columns from the right, so that adjoining taller columns on the left
preserves all earlier hooks. The product is positive and bounded by
the number of boxes raised to itself, including for the empty diagram. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Combinatorics.HookProduct

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} (f : PTm 2) {i j N x L : PTm n}

def sizeBody (f : PTm 2) : PTm 2 := succ (var 0)*f
def boxes (N x : PTm n) := ap2 (sumF (sizeBody f)) N x

/-- The hook in row `t` (from the top) of copy `j` at height `i+1`.
The prefix difference counts the shorter columns reaching this row. -/
def hook (i j t x : PTm n) :=
  succ (monus i t + j + monus (ap2 (sumF f) i x) (ap2 (sumF f) t x))

def cellBody (f : PTm 2) : PTm 2 :=
  let z := sndT (var 1)
  hook f (fstT z) (fstT (var 1)) (var 0) (sndT z)

def columnBody (f : PTm 2) : PTm 2 :=
  ap2 (prodF (cellBody f)) (succ (fstT (var 1))) (pairT (var 0) (var 1))

def heightBody (f : PTm 2) : PTm 2 :=
  ap2 (prodF (columnBody f)) f (pairT (var 0) (var 1))

def hooks (N x : PTm n) := ap2 (prodF (heightBody f)) N x

ipra_subst boxes
ipra_subst hook
ipra_subst hooks

theorem size_at (i x : PTm n) :
    inst2 (sizeBody f) i x = succ i * inst2 f i x := by simp [sizeBody,inst2]

theorem cell_at (i j t x : PTm n) :
    Γ ⊢[PRAAx] inst2 (cellBody f) t (pairT j (pairT i x)) ≐ hook f i j t x := by
  ipra_eval [cellBody,subst_hook]

theorem column_at (i j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (columnBody f) j (pairT i x) ≐
      ap2 (prodF (cellBody f)) (succ i) (pairT j (pairT i x)) := by
  ipra_eval [columnBody]

theorem height_at (i x : PTm n) :
    inst2 (heightBody f) i x = ap2 (prodF (columnBody f)) (inst2 f i x) (pairT i x) := by
  simp [heightBody,inst2]

theorem positive (N x : PTm n) : Γ ⊢[PRAAx] le one (hooks f N x) := by
  apply prod_one_le_bounded
  ipra_enter [_hi]
  rw [height_at]
  apply prod_one_le_bounded
  ipra_enter [_hj] using [subst_inst2]
  refine le_congr (.eqRefl _) (column_at _ _ _ _).eqSymm (prod_one_le_bounded _ _ _ ?_)
  ipra_enter [_ht]
  exact le_congr (.eqRefl _) (cell_at _ _ _ _ _).eqSymm (Common.one_le_succ _)

theorem hook_le (t : PTm n) (hj : Γ ⊢[PRAAx] lt j (inst2 f i x)) :
    Γ ⊢[PRAAx] le (hook f i j t x) (boxes f (succ i) x) := by
  have shorter : Γ ⊢[PRAAx] le (ap2 (sumF f) i x) (boxes f i x) := by
    apply sum_le_params
    ipra_enter [_hq]
    rw [size_at]
    exact le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ (Common.one_le_succ _))
  have copies := mul_le_mul_left (succ i) hj
  unfold boxes
  ipra_rw [sum_succ']
  rw [size_at]
  exact le_trans (b := boxes f i x + succ i * succ j)
    (by unfold hook; ipra_le! with [Common.monus_le_self i t,
      Common.monus_le_self (ap2 (sumF f) i x) (ap2 (sumF f) t x),shorter])
    (add_le_add₂ (le_refl _) copies)

theorem column_le (hj : Γ ⊢[PRAAx] lt j (inst2 f i x)) :
    Γ ⊢[PRAAx] le (inst2 (columnBody f) j (pairT i x)) (pw (boxes f (succ i) x) (succ i)) := by
  refine le_congr (column_at _ _ _ _).eqSymm (.eqRefl _) (prod_le_pow_of_bounded _ _ _ _ ?_)
  ipra_enter [_ht] with [hj] using [subst_inst2,subst_boxes,pw]
  exact le_congr (cell_at _ _ _ _ _).eqSymm (.eqRefl _) (hook_le _ _ hj)

theorem height_le (i x : PTm n) :
    Γ ⊢[PRAAx] le (inst2 (heightBody f) i x) (pw (boxes f (succ i) x) (inst2 (sizeBody f) i x)) := by
  rw [height_at,size_at]
  refine le_congr (.eqRefl _) (pw_pow _ _ _) (prod_le_pow_of_bounded _ _ _ _ ?_)
  ipra_enter [hj] using [subst_inst2,subst_boxes,pw]
  exact column_le _ hj

private theorem step (i x : PTm n)
    (ih : Γ ⊢[PRAAx] le (hooks f i x) (pw (boxes f i x) (boxes f i x))) :
    Γ ⊢[PRAAx] le (hooks f (succ i) x) (pw (boxes f (succ i) x) (boxes f (succ i) x)) := by
  have size : Γ ⊢[PRAAx] boxes f (succ i) x ≐ boxes f i x + inst2 (sizeBody f) i x := sum_succ' _ _ _
  have mono := le_congr (.eqRefl _) size.eqSymm (le_add_right _ _)
  exact le_congr (prod_succ _ _ _).eqSymm
    ((congrAp2 powF size (.eqRefl _)).eqTrans (pw_add _ _ _)).eqSymm
    (Common.mul_le_mul (le_trans ih (pw_le_pw _ mono)) (height_le f i x))

theorem bound (N x : PTm n) :
    Γ ⊢[PRAAx] le (hooks f N x) (pw (boxes f N x) (boxes f N x)) := by
  ipra_qfind_upto N with
    (le (hooks f (var 0) (Syn.shift x)) (pw (boxes f (var 0) (Syn.shift x)) (boxes f (var 0) (Syn.shift x))))
    (le_QF _ _) only [subst_hooks,subst_boxes,subst_le,pw,subst_ap2]
  · unfold hooks boxes
    ipra_rw [prod_zero,sum_zero,pw_zero]
    exact le_refl _
  · exact step _ _ _ Prf.hyp1

/-- For `d` disjoint copies, take the product over copies before squaring. -/
theorem copies_bound (d : PTm n) (hd : Γ ⊢[PRAAx] le one d) (hL : Γ ⊢[PRAAx] le one L)
    (budget : Γ ⊢[PRAAx] le (d*boxes f N x) L) :
    Γ ⊢[PRAAx] le (pw (hooks f N x) d) (pw L L) := by
  have fits := le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ hd)) budget
  have localBound := le_trans (bound f N x) (pw_le_pw _ fits)
  exact le_trans (le_congr (.eqRefl _) (pw_pow _ _ _) (pw_le_pw d localBound))
    (pw_le_pw_exp hL (le_congr (mul_comm _ _) (.eqRefl _) budget))

#print axioms subst_boxes
#print axioms subst_hook
#print axioms subst_hooks
#print axioms size_at
#print axioms cell_at
#print axioms column_at
#print axioms height_at
#print axioms positive
#print axioms hook_le
#print axioms column_le
#print axioms height_le
#print axioms step
#print axioms bound
#print axioms copies_bound

end LeanProofs.IPRA.Combinatorics.HookProduct
