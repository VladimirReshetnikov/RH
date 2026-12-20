import IPRADerivations.Algebra.FiniteAlgebra.ResidueRowSign

/-!
# Arbitrary repeated rows in the residue determinant

A bounded iteration exchanges adjacent rows to move the first of two
equal rows next to the second. The adjacent exchanges preserve whether
each literal determinant coordinate is zero.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueRowMovement

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr add_lt_left)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimeAdjacentPermutationSwap (tau_right tau_after)
open HeckeColengthResidueDeterminant (residueDeterminant subst_residueDeterminant)
open HeckeColengthResidueRowPair
  (exchange_residue_rows_cell_at equalResidueRows subst_equalResidueRows equal_residue_rows_at
    residue_determinant_zero_of_adjacent_equal_rows)
open HeckeColengthResidueDeterminant (residue_determinant_coordinate_reduced)
open HeckeColengthResidueRowSign (move_residue_row_determinant_sign)
open LeanProofs.IPRA.AnalyticNumberTheory.ResidueSigns (residue_sign_zero_iff)

set_option autoImplicit false

variable {k : ℕ} {Γ : List (Fm PTm k)}

theorem cell_congr {A B r s : PTm k} (c : PTm k)
    (h : Γ ⊢[PRAAx] A ≐ B) (hr : Γ ⊢[PRAAx] r ≐ s) :
    Γ ⊢[PRAAx] cell A r c ≐ cell B s c :=
  entry_congr (entry_congr h hr) (.eqRefl c)

/-- Read the moved row and an untouched row to its right at a live column. -/
theorem move_residue_row_cells (A m i j K c : PTm k)
    (hK : Γ ⊢[PRAAx] le (succ (i+K)) j) (hj : Γ ⊢[PRAAx] lt j m) (hc : Γ ⊢[PRAAx] lt c m) :
    Γ ⊢[PRAAx] (cell (moveResidueRow A m i K) (i+K) c ≐ cell A i c) ⋏
      (cell (moveResidueRow A m i K) j c ≐ cell A j c) := by
  ipra_induct_upto K using [subst_cell, subst_moveResidueRow]
  · have start := move_residue_row_zero (Γ := Γ) A m i
    exact .andI (cell_congr c start (add_zero i)) (cell_congr c start (.eqRefl j))
  · ipra_step [ih, ht] with [hK, hj, hc]
    let r := Syn.shift i + (var 0 : PTm (k+1))
    let B := moveResidueRow (Syn.shift A) (Syn.shift m) (Syn.shift i) (var 0)
    have skip := le_trans (Order.succ_le_succ (add_lt_left (Syn.shift i) ht)) hK
    have active := lt_of_le_of_lt (le_trans (le_succ_self (succ r)) skip) hj
    refine .andI ?_ ?_
    · exact (cell_congr _ (move_residue_row_succ _ _ _ _) (add_succ _ _)).eqTrans
        ((exchange_residue_rows_cell_at B _ r _ _ active hc).eqTrans
          ((cell_congr _ (.eqRefl B) (tau_right r)).eqTrans ih.andE₁))
    · exact (cell_congr _ (move_residue_row_succ _ _ _ _) (.eqRefl _)).eqTrans
        ((exchange_residue_rows_cell_at B _ r _ _ hj hc).eqTrans
          ((cell_congr _ (.eqRefl B) (tau_after r _ skip)).eqTrans ih.andE₂))

/-- Moving a row through (K) live exchanges preserves detection of zero. -/
theorem move_residue_row_zero_iff (q T D U A m i K l : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hl : Γ ⊢[PRAAx] lt l D)
    (hK : Γ ⊢[PRAAx] lt (i+K) m) :
    Γ ⊢[PRAAx] Fm.iff (entry (residueDeterminant q T D U A m) l ≐ zero)
      (entry (residueDeterminant q T D U (moveResidueRow A m i K) m) l ≐ zero) :=
  residue_sign_zero_iff q (par K) _ _ hq (par_cases K)
    (residue_determinant_coordinate_reduced q T D U A m l hq hl)
    (move_residue_row_determinant_sign q T D U A m i K l hq hl hK)

private theorem reversed_rows (A m i j : PTm k)
    (agree : Γ ⊢[PRAAx] equalResidueRows A m i j) :
    Γ ⊢[PRAAx] equalResidueRows A m j i :=
  .allI (.impI ((agree.allOpen.wk.impE Prf.hyp0).eqSymm))

private theorem residue_determinant_zero_of_ordered_equal_rows (q T D U A m i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hl : Γ ⊢[PRAAx] lt l D)
    (hij : Γ ⊢[PRAAx] lt i j) (hj : Γ ⊢[PRAAx] lt j m)
    (agree : Γ ⊢[PRAAx] equalResidueRows A m i j) :
    Γ ⊢[PRAAx] entry (residueDeterminant q T D U A m) l ≐ zero := by
  let K := monus j (succ i)
  let B := moveResidueRow A m i K
  let r := i+K
  have eq : Γ ⊢[PRAAx] succ r ≐ j := (succ_add i K).eqSymm.eqTrans (eq_add_of_le hij).eqSymm
  have hK : Γ ⊢[PRAAx] le (succ r) j := le_congr eq.eqSymm (.eqRefl j) (le_refl j)
  have hAdjacent : Γ ⊢[PRAAx] lt (succ r) m := lt_congr eq.eqSymm (.eqRefl m) hj
  have adjacent : Γ ⊢[PRAAx] equalResidueRows B m r (succ r) := by
    unfold equalResidueRows
    ipra_enter [hc] with [hK, hj, eq, agree] using [B, r]
    have read := move_residue_row_cells (Syn.shift A) _ _ _ (Syn.shift K) (var 0) hK hj hc
    have equal := equal_residue_rows_at _ _ _ _ _ agree hc
    exact read.andE₁.eqTrans (equal.eqTrans
      ((cell_congr _ (.eqRefl _) eq).eqTrans read.andE₂).eqSymm)
  have vanishes := residue_determinant_zero_of_adjacent_equal_rows q T D U B m r l hq hl hAdjacent adjacent
  exact (move_residue_row_zero_iff q T D U A m i K l hq hl (le_trans (le_succ_self _) hAdjacent)).iffMpr vanishes

/-- The literal determinant coordinate vanishes whenever two distinct
live rows of the residue table agree. -/
theorem residue_determinant_zero_of_equal_rows (q T D U A m i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hl : Γ ⊢[PRAAx] lt l D)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) (hne : Γ ⊢[PRAAx] neg (i ≐ j))
    (agree : Γ ⊢[PRAAx] equalResidueRows A m i j) :
    Γ ⊢[PRAAx] entry (residueDeterminant q T D U A m) l ≐ zero :=
  .orE (Order.lt_or_gt_of_ne hne)
    (residue_determinant_zero_of_ordered_equal_rows q T D U A m i j l hq.wk hl.wk Prf.hyp0 hj.wk agree.wk)
    (residue_determinant_zero_of_ordered_equal_rows q T D U A m j i l hq.wk hl.wk Prf.hyp0 hi.wk
      (reversed_rows A m i j agree).wk)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueRowMovement
