import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithSourceColumns
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithEliminationWidth
import IPRADerivations.Foundations.BoundedSyntax

/-! The literal tape of original column addresses stays strictly increasing
through each computed ordered deletion. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithColumnOrder

open_ipra exports
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula bit bit_subst bounded_reflection)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationDeletion (slot slot_bound slot_strict)
open HeckeColengthSmithBasisPrefix (smithBasisPivotColumn)
open HeckeColengthSmithElimination (smithElimination smithStateField subst_smithElimination subst_smithStateField)
open HeckeColengthSmithEliminationWidth (smith_elimination_width smith_elimination_width_succ)
open HeckeColengthSmithSourceColumns (smithColumnAdvance smithColumnPrefix
  subst_smithColumnPrefix subst_smithColumnAdvance smith_column_advance_at
  smith_column_prefix_zero_at smith_column_prefix_succ)

set_option autoImplicit false
set_option maxHeartbeats 870000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def strictBefore (columns j : PTm k) : Fm PTm k :=
  .all (lt (var 0) (Syn.shift j) ⟶
    lt (entry (Syn.shift columns) (var 0)) (entry (Syn.shift columns) (Syn.shift j)))
ipra_subst strictBefore [subst_lt, subst_entry, Syn.subst_shift, Syn.shift_subst]

/-- Active original addresses increase strictly in current slot order. -/
def strictColumns (columns n : PTm k) : Fm PTm k :=
  .all (lt (var 0) (Syn.shift n) ⟶ strictBefore (Syn.shift columns) (var 0))
ipra_subst strictColumns [subst_lt, subst_strictBefore, Syn.subst_shift, Syn.shift_subst]

private def strictSyntax (columns n : PTm k) : BFm k :=
  let src := Syn.shift (Syn.shift columns)
  .all n (.all (var 0) (BFm.lt (entry src (var 0)) (entry src (var (Fin.succ 0)))))

private def strictColumnsBit (columns n : PTm k) : PTm k :=
  bit (strictSyntax (var 0) (var 1)) ![columns,n]
ipra_subst strictColumnsBit [bit_subst]

private theorem strict_columns_reflect (columns n : PTm k) :
    Γ ⊢[PRAAx] Fm.iff (strictColumnsBit columns n ≐ one) (strictColumns columns n) := by
  simpa only [strictColumnsBit, strictSyntax, strictColumns, strictBefore, formula, BFm.lt, BFm.le,
    lt, le, PTm.subst_monus, Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_le, subst_entry, Syn.shift,
    Syn.subst_var, Syn.up_zero, Syn.up_succ, Foundations.BoundedFormulas.subst_up_shift',
    one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons] using
    bounded_reflection (Γ := Γ) (strictSyntax (var 0) (var 1)) ![columns,n]

theorem strict_columns_at (columns n i j : PTm k)
    (order : Γ ⊢[PRAAx] strictColumns columns n) (hj : Γ ⊢[PRAAx] lt j n) (hij : Γ ⊢[PRAAx] lt i j) :
    Γ ⊢[PRAAx] lt (entry columns i) (entry columns j) := by
  have inside : Γ ⊢[PRAAx] strictBefore columns j := by
    ipra_elim order at j with [hj] using [strictColumns]
  ipra_elim inside at i with [hij] using [strictBefore]

/-- Address equality on one strictly increasing active tape determines the slot. -/
theorem strict_columns_injective (columns n i j : PTm k)
    (order : Γ ⊢[PRAAx] strictColumns columns n)
    (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n)
    (same : Γ ⊢[PRAAx] entry columns i ≐ entry columns j) :
    Γ ⊢[PRAAx] i ≐ j := by
  refine .orE (lt_or_le i j) ?_ ?_
  · have inc := strict_columns_at columns n i j order.wk hj.wk Prf.hyp0
    exact lt_irrefl (entry columns i) _ (lt_congr (.eqRefl _) same.wk.eqSymm inc)
  · refine .orE (lt_or_eq_of_le Prf.hyp0) ?_ (Prf.hyp0.eqSymm)
    exact lt_irrefl (entry columns j) _
      (lt_congr (.eqRefl _) same.wk2 (strict_columns_at columns n j i order.wk2 hi.wk2 Prf.hyp0))

/-- Surviving addresses have the same order as before the literal deletion. -/
theorem smith_column_advance_ordered (P p H state columns : PTm k)
    (width : Γ ⊢[PRAAx] smithStateField state 1 ≐ succ (pred (smithStateField state 1)))
    (order : Γ ⊢[PRAAx] strictColumns columns (smithStateField state 1)) :
    Γ ⊢[PRAAx] strictColumns (smithColumnAdvance P p H state columns) (pred (smithStateField state 1)) := by
  ipra_enter [hj, hij] with [width, order] using [subst_smithStateField]
  exact lt_congr
    (smith_column_advance_at _ _ _ _ _ _ (lt_of_lt_of_le hij (le_of_lt hj))).eqSymm
    (smith_column_advance_at _ _ _ _ _ _ hj).eqSymm
    (strict_columns_at _ _ _ _ order (lt_congr (.eqRefl _) width.eqSymm (slot_bound _ _ _ hj))
      (slot_strict _ _ _ hij))

private theorem smith_initial_columns_ordered (P C p H A n U : PTm k) :
    Γ ⊢[PRAAx] strictColumns (smithColumnPrefix P C p H A n U zero) n := by
  ipra_enter [hj, hij]
  exact lt_congr
    (smith_column_prefix_zero_at _ _ _ _ _ _ _ _ (lt_of_lt_of_le hij (le_of_lt hj))).eqSymm
    (smith_column_prefix_zero_at _ _ _ _ _ _ _ _ hj).eqSymm hij

private theorem strict_columns_bit_congr {X Y m n : PTm k} (columns : Γ ⊢[PRAAx] X ≐ Y)
    (width : Γ ⊢[PRAAx] m ≐ n) :
    Γ ⊢[PRAAx] strictColumnsBit X m ≐ strictColumnsBit Y n := by
  ipra_congr (strictColumnsBit (var 0) (var 1) : PTm 2) with [columns, width]

/-- The computed active tape is strictly increasing at every bounded stage. -/
theorem smith_column_prefix_ordered (P C p H A n U N : PTm k)
    (bound : Γ ⊢[PRAAx] le N n) :
    Γ ⊢[PRAAx] strictColumns (smithColumnPrefix P C p H A n U N)
      (smithStateField (smithElimination P C p H A n U N) 1) := by
  refine (strict_columns_reflect _ _).iffMp ?_
  ipra_qfind_upto N with
    (strictColumnsBit (smithColumnPrefix (Syn.shift P) (Syn.shift C) (Syn.shift p) (Syn.shift H)
      (Syn.shift A) (Syn.shift n) (Syn.shift U) (var 0))
      (smithStateField (smithElimination (Syn.shift P) (Syn.shift C) (Syn.shift p) (Syn.shift H)
        (Syn.shift A) (Syn.shift n) (Syn.shift U) (var 0)) 1) ≐ one)
    [subst_smithStateField]
  · exact (strict_columns_bit_congr (.eqRefl _)
      ((smith_elimination_width P C p H A n U zero).eqTrans (monus_zero n))).eqTrans
      ((strict_columns_reflect _ n).iffMpr (smith_initial_columns_ordered P C p H A n U))
  · exact (strict_columns_bit_congr (smith_column_prefix_succ _ _ _ _ _ _ _ _)
      ((smith_elimination_width (Syn.shift P) (Syn.shift C) (Syn.shift p) (Syn.shift H)
        (Syn.shift A) (Syn.shift n) (Syn.shift U) (succ (var 0))).eqTrans
        ((monus_succ _ _).eqTrans (congrPred (smith_elimination_width _ _ _ _ _ _ _ (var 0)).eqSymm)))).eqTrans
      ((strict_columns_reflect _ _).iffMpr
        (smith_column_advance_ordered _ _ _ _ _
          (smith_elimination_width_succ (Syn.shift P) (Syn.shift C) (Syn.shift p) (Syn.shift H)
            (Syn.shift A) (Syn.shift n) (Syn.shift U) (var 0)
            (lt_of_lt_of_le Prf.hyp0 (Order.shift_le bound).wk2))
          ((strict_columns_reflect _ _).iffMp Prf.hyp1)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithColumnOrder
