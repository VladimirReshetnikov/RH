import IPRADerivations.Analysis.Polynomials.Valuations.NewtonCoefficientBound

/-!
# Recovering a small evaluation from consecutive divided differences

Write D(r,i) for the valuation of a divided difference on the consecutive
nodes i,…,i+r. Its two parents have minimum at most D(r,i) plus the
valuation of the difference of the endpoint nodes. Only the sum of
one such loss per row is paid in passing from a Newton coefficient to
an evaluation, even when several parent valuations coincide.
-/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.DividedDifferences

open_ipra exports
open NewtonDeflation (seed chain)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D loss f F : PTm 2} {j k r i z w m x y G : PTm n}

def width (j r : PTm n) := succ (monus j r)
ipra_subst width

def row (D : PTm 2) (z j r : PTm n) :=
  valMinOver D (width j r) (pairT r z)
ipra_subst row [subst_width,subst_valMinOver,subst_pairT]

def firstColumn (D : PTm 2) : PTm 2 :=
  inst2 D zero (pairT (var 0) (var 1))

theorem firstColumn_at (D : PTm 2) (r z : PTm n) :
    inst2 (firstColumn D) r z = inst2 D zero (pairT r z) := by
  change Syn.subst ![r,z] (firstColumn D) = _
  simp [firstColumn,subst_inst2]

def adjacent (D : PTm 2) (z r i a : PTm n) :=
  valLE (valMin (inst2 D i (pairT r z)) (inst2 D (succ i) (pairT r z)))
    (valAdd (inst2 D i (pairT (succ r) z)) a)
ipra_subst adjacent [subst_valLE,subst_valMin,subst_valAdd,subst_inst2,subst_pairT]

def nextRow (D : PTm 2) (z j r a : PTm n) :=
  Fm.all (lt (var 0) (width (Syn.shift j) (succ (Syn.shift r))) ⟶
    adjacent D (Syn.shift z) (Syn.shift r) (var 0) (Syn.shift a))
ipra_subst nextRow [subst_width,subst_adjacent,Syn.subst_shift,Syn.shift_subst]

/-- The local valuation inequality for every consecutive divided difference. -/
def triangle (D loss : PTm 2) (z w j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift j) ⟶ nextRow D (Syn.shift z) (Syn.shift j) (var 0)
    (inst2 loss (var 0) (Syn.shift w)))
ipra_subst triangle [subst_nextRow,subst_inst2,Syn.subst_shift,Syn.shift_subst]

private theorem parents {a : PTm n} (hr : Γ ⊢[PRAAx] lt r j)
    (h : Γ ⊢[PRAAx] nextRow D z j r a) (hi : Γ ⊢[PRAAx] lt i (width j (succ r))) :
    Γ ⊢[PRAAx] valLE (row D z j r) (valAdd (inst2 D i (pairT (succ r) z)) a) := by
  ipra_specialize h at i as e with [hi] using [nextRow,subst_width,subst_adjacent]
  have hi' : Γ ⊢[PRAAx] lt (succ i) (width j r) :=
    lt_congr (.eqRefl _) (congrSucc (Common.monus_succ_of_lt hr)).eqSymm (Order.succ_le_succ hi)
  exact valLE_trans (valLE_min (valMinOver_le D _ (lt_of_le_of_lt (le_succ_self _) hi'))
    (valMinOver_le D _ hi')) e

theorem row_step (h : Γ ⊢[PRAAx] triangle D loss z w j) (hr : Γ ⊢[PRAAx] lt r j) :
    Γ ⊢[PRAAx] valLE (row D z j r) (valAdd (row D z j (succ r)) (inst2 loss r w)) := by
  ipra_specialize h at r as e with [hr] using [triangle,subst_nextRow,subst_inst2]
  have hi : Γ ⊢[PRAAx] le one (width j (succ r)) := Common.one_le_succ _
  exact valLE_trans (parents hr e (valArgmin_lt D _ hi))
    (valAdd_mono (valMinOver_eq_valArgmin D _ hi).andE₂ (valLE_refl _))

private theorem accumulate (h : Γ ⊢[PRAAx] triangle D loss z w j) (hr : Γ ⊢[PRAAx] lt r j)
    (ih : Γ ⊢[PRAAx] valLE G (valAdd (row D z j r) (valSum loss r w))) :
    Γ ⊢[PRAAx] valLE G (valAdd (row D z j (succ r)) (valSum loss (succ r) w)) := by
  have t := valAdd_mono (row_step h hr) (valLE_refl (valSum loss r w))
  ipra_rw [valSum_succ] using [subst_valLE,subst_valAdd]
  exact valLE_trans ih (valLE_trans t (valLE_trans (valAdd_assoc _ _ _).andE₁
    (valAdd_mono (valLE_refl _) (valAdd_comm _ _).andE₁)))

theorem rows (h : Γ ⊢[PRAAx] triangle D loss z w j) (hk : Γ ⊢[PRAAx] le k j) :
    Γ ⊢[PRAAx] valLE (row D z j zero) (valAdd (row D z j k) (valSum loss k w)) := by
  ipra_induct_upto k (valLE_QF _ _) using [subst_row,subst_valLE,subst_valAdd,subst_valSum]
  · ipra_rw [valSum_zero] using [subst_valLE,subst_valAdd]
    exact (valAdd_zero_right _).andE₂
  · ipra_step [ih,hr] with [h,hk] using
      [subst_row,subst_valLE,subst_valAdd,subst_valSum,subst_triangle]
    exact accumulate h (lt_of_lt_of_le hr hk) ih

theorem at_column (h : Γ ⊢[PRAAx] triangle D loss z w j) (hk : Γ ⊢[PRAAx] lt k (succ j)) :
    Γ ⊢[PRAAx] valLE (row D z j zero)
      (valAdd (inst2 (firstColumn D) k z) (valSum loss j w)) := by
  have leK : Γ ⊢[PRAAx] le k j := Order.le_of_lt_succ hk
  have a : Γ ⊢[PRAAx] valLE (valSum loss k w) (valSum loss j w) := by
    have sum := valSum_shift_split (Γ := Γ) loss k (monus j k) w
    exact valLE_trans (valAdd_le_left _ _) (valLE_trans sum.andE₂
      (valEq_of_eq (show Γ ⊢[PRAAx] valSum loss (k + monus j k) w ≐ valSum loss j w by
        ipra_rw [← eq_add_of_le leK] using [subst_valSum])).andE₁)
  rw [firstColumn_at]
  exact valLE_trans (rows h leK) (valAdd_mono (valMinOver_le D _ (Common.one_le_succ _)) a)

theorem column_bound (h : Γ ⊢[PRAAx] triangle D loss z w j)
    (b : Γ ⊢[PRAAx] valLE (valMinOver (firstColumn D) (succ j) z) G) :
    Γ ⊢[PRAAx] valLE (row D z j zero) (valAdd G (valSum loss j w)) := by
  have hj := Common.one_le_succ (Γ := Γ) j
  exact valLE_trans (at_column h (valArgmin_lt (firstColumn D) z hj))
    (valAdd_mono (valLE_trans (valMinOver_eq_valArgmin _ _ hj).andE₂ b) (valLE_refl _))

/-- Index of the evaluation of least valuation among nodes 0,…,j. -/
def node (D : PTm 2) (z j : PTm n) := valArgmin D (succ j) (pairT zero z)
ipra_subst node [subst_valArgmin,subst_pairT]

theorem node_le (D : PTm 2) (z j : PTm n) : Γ ⊢[PRAAx] le (node D z j) j :=
  Order.le_of_lt_succ (valArgmin_lt D (pairT zero z) (Common.one_le_succ _))

theorem evaluate (hm : Γ ⊢[PRAAx] le one m) (s : Γ ⊢[PRAAx] seed f F m x y)
    (c : Γ ⊢[PRAAx] chain F (firstColumn D) m y z (valArgminLast f m x))
    (h : Γ ⊢[PRAAx] triangle D loss z w (valArgminLast f m x)) :
    let j := valArgminLast f m x
    Γ ⊢[PRAAx] valLE (inst2 D (node D z j) (pairT zero z))
      (valAdd (valMinOver f m x) (valSum loss j w)) := by
  have b := column_bound h (NewtonDeflation.bound hm s c)
  unfold row width at b
  ipra_rw [monus_zero] at b using [subst_valLE,subst_valMinOver]
  exact valLE_trans (valMinOver_eq_valArgmin _ _ (Common.one_le_succ _)).andE₂ b

#print axioms row_step
#print axioms rows
#print axioms evaluate

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.DividedDifferences
