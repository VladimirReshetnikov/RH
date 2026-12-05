import IPRADerivations.Analysis.RationalArithmetic.Spans.Pivoting.GaussianRationalPivotColumnRestriction
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRankNullityCriterion

/-!
# A rank-many row table with the same right kernel

Read each nonzero pivot tag in column order and take the corresponding
row of the computed reduced matrix. Every other reduced row vanishes.
The resulting table has exactly the computed rank as its row count and
shares the right kernel of the original rectangular table.
-/

namespace LeanProofs.IPRA.Analysis.GaussianRationalPivotRowBasis

open_ipra exports
open GaussianRationalRankNullityCriterion (rank subst_rank finalMatrix subst_finalMatrix finalHistory
  subst_finalHistory tag_row_bound)
open GaussianRationalEliminationLoop (matrix_shape final_null_equivalence)
open GaussianRationalRowElimination (shape subst_shape rowDot dotBody dotData subst_dotData dot_body_at
  nullRows subst_nullRows null_at)
open GaussianRationalPivotColumnRestriction (retainedColumn retained_count retained_column_marked)
open GaussianRationalFreeColumnVector (pivotRow subst_pivotRow field_zero_row_dot)
open GaussianRationalPivotHistoryCount (markedBody marked_body_at marked_one)

open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPivotSearch (available available_cases available_unmarked)
open GaussianRationalEliminationTagProfile (column column_found)
open GaussianRationalAnnihilatorVector (reduced_unmarked_row)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (sel_rank sel_spec rank_lt_size)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original slot of the selected pivot row in the final elimination matrix. -/
def rowIndex (H N i : PTm n) : PTm n := pivotRow H (retainedColumn H N i)

ipra_subst rowIndex [subst_pivotRow, retainedColumn, Foundations.FilteredEnumerationCode.subst_sel]

private def basisData (A R N : PTm n) : PTm n :=
  pairT (finalMatrix A R N) (pairT (finalHistory A R N) N)

ipra_subst basisData [subst_pairT, subst_finalMatrix, subst_finalHistory]

private def basisBody : PTm 2 :=
  entry (fstT (var 1)) (rowIndex (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0))

/-- One row per nonzero pivot tag, in the order of the marked columns. -/
def pivotRows (A R N : PTm n) : PTm n :=
  sequence basisBody (rank A R N) (basisData A R N)

ipra_subst pivotRows [subst_sequence, subst_rank, subst_basisData]

/-- Read a pivot row directly from its slot in the final elimination matrix. -/
theorem pivot_rows_lookup (A R N i : PTm n) (hi : Γ ⊢[PRAAx] lt i (rank A R N)) :
    Γ ⊢[PRAAx] entry (pivotRows A R N) i ≐
      entry (finalMatrix A R N) (rowIndex (finalHistory A R N) N i) := by
  refine (sequence_decode basisBody hi).eqTrans ?_
  simp only [basisBody, inst2, subst_entry, subst_rowIndex, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  let d := basisData A R N
  have e : Γ ⊢[PRAAx] fstT d ≐ finalMatrix A R N := fst_pair _ _
  have tail : Γ ⊢[PRAAx] sndT d ≐ pairT (finalHistory A R N) N := snd_pair _ _
  refine entry_congr e ?_
  ipra_congr (rowIndex (var 0) (var 1) (var 2) : PTm 3)
    with [(congrFst tail).eqTrans (fst_pair _ _), (congrSnd tail).eqTrans (snd_pair _ _), .eqRefl i]
    using [subst_rowIndex]

/-- Each selected pivot row names a live slot in the final elimination matrix. -/
theorem row_index_bound (A R N i : PTm n) (hi : Γ ⊢[PRAAx] lt i (rank A R N)) :
    Γ ⊢[PRAAx] lt (rowIndex (finalHistory A R N) N i) R := by
  let H := finalHistory A R N
  let j := retainedColumn H N i
  have hk := lt_congr (.eqRefl _) (retained_count H N).eqSymm hi
  have hj : Γ ⊢[PRAAx] lt j N := (sel_spec markedBody hk).andE₁
  exact tag_row_bound A R N j hj (retained_column_marked H N i hk)

private theorem pivot_rows_at_tag (A R N j r : PTm n) (hj : Γ ⊢[PRAAx] lt j N)
    (htag : Γ ⊢[PRAAx] entry (finalHistory A R N) j ≐ succ r) :
    let k := Foundations.FilteredEnumeration.rank markedBody j (finalHistory A R N)
    Γ ⊢[PRAAx] lt k (rank A R N) ⋏
      (entry (pivotRows A R N) k ≐ entry (finalMatrix A R N) r) := by
  let H := finalHistory A R N
  let k := Foundations.FilteredEnumeration.rank markedBody j H
  have nz : Γ ⊢[PRAAx] neg (entry H j ≐ zero) :=
    .impI (succ_ne_zero (htag.wk.eqSymm.eqTrans Prf.hyp0))
  have oneBit := marked_one H j nz
  have kept : Γ ⊢[PRAAx] neg (inst2 markedBody j H ≐ zero) := by
    rw [marked_body_at]
    exact .impI (succ_ne_zero (oneBit.wk.eqSymm.eqTrans Prf.hyp0))
  have hk : Γ ⊢[PRAAx] lt k (rank A R N) :=
    lt_congr (.eqRefl _) (retained_count H N) (rank_lt_size markedBody hj kept)
  have sel := sel_rank markedBody hj kept
  have index : Γ ⊢[PRAAx] rowIndex H N k ≐ r :=
    (congrMonus ((entry_congr (.eqRefl H) sel).eqTrans htag) (.eqRefl _)).eqTrans
      ((succ_monus_succ r zero).eqTrans (monus_zero r))
  exact .andI hk ((pivot_rows_lookup A R N k hk).eqTrans (entry_congr (.eqRefl _) index))

private theorem finalMatrix_row_length (A R N i : PTm n) (hA : Γ ⊢[PRAAx] shape A R N)
    (hi : Γ ⊢[PRAAx] lt i R) : Γ ⊢[PRAAx] length (entry (finalMatrix A R N) i) ≐ N := by
  ipra_elim (matrix_shape A R N N hA).andE₂ at i with [hi] using [finalMatrix]

/-- The actual compressed table has the computed rank as its row count. -/
theorem pivot_rows_shape (A R N : PTm n) (hA : Γ ⊢[PRAAx] shape A R N) :
    Γ ⊢[PRAAx] shape (pivotRows A R N) (rank A R N) N := by
  refine .andI (sequence_length _ _ _) ?_
  ipra_enter [hi] with [hA]
  exact (congrFst (pivot_rows_lookup _ _ _ (var 0) hi)).eqTrans
    (finalMatrix_row_length _ _ _ _ hA (row_index_bound _ _ _ (var 0) hi))

/-- The computed dot product only depends on the sequence of row entries. -/
theorem row_dot_congr_of_entry {A B N l i j : PTm n} (h : Γ ⊢[PRAAx] entry A i ≐ entry B j) :
    Γ ⊢[PRAAx] rowDot A N l i ≐ rowDot B N l j := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hk] with [h]
  exact (dot_body_at _ _ _ (var 0)).eqTrans
    ((qmul_congr (entry_congr h (.eqRefl _)) (.eqRefl _)).eqTrans (dot_body_at _ _ _ _).eqSymm)

private theorem final_null_of_pivot_rows (A R N l : PTm n)
    (hA : Γ ⊢[PRAAx] shape A R N) (h : Γ ⊢[PRAAx] nullRows (pivotRows A R N) (rank A R N) N l) :
    Γ ⊢[PRAAx] nullRows (finalMatrix A R N) R N l := by
  ipra_enter [hr] with [hA, h]
  refine .orE (available_cases (finalHistory (Syn.shift A) (Syn.shift R) (Syn.shift N)) (Syn.shift N) (var 0)) ?_ ?_
  · exact (fun hit => (row_dot_congr_of_entry hit.andE₂).eqSymm.eqTrans (null_at _ _ _ _ _ h.wk hit.andE₁))
      ((fun tag => pivot_rows_at_tag _ _ _ _ _ tag.andE₁ tag.andE₂) (column_found _ _ _ Prf.hyp0))
  · exact field_zero_row_dot _ _ _ _ (reduced_unmarked_row _ _ _ _ hA.wk hr.wk (available_unmarked _ _ _ Prf.hyp0))

private theorem pivot_rows_null_of_final (A R N l : PTm n)
    (h : Γ ⊢[PRAAx] nullRows (finalMatrix A R N) R N l) :
    Γ ⊢[PRAAx] nullRows (pivotRows A R N) (rank A R N) N l := by
  ipra_enter [hi] with [h]
  exact (row_dot_congr_of_entry (pivot_rows_lookup _ _ _ (var 0) hi)).eqTrans
    (null_at _ _ _ _ _ h (row_index_bound _ _ _ (var 0) hi))

/-- Selecting exactly the marked pivot rows preserves the original right kernel. -/
theorem pivot_rows_null_iff (A R N l : PTm n) (hA : Γ ⊢[PRAAx] shape A R N) :
    Γ ⊢[PRAAx] Fm.iff (nullRows (pivotRows A R N) (rank A R N) N l) (nullRows A R N l) := by
  have eq := final_null_equivalence A R N l hA
  exact .andI (.impI (eq.wk.iffMpr (final_null_of_pivot_rows A R N l hA.wk Prf.hyp0)))
    (.impI (pivot_rows_null_of_final A R N l (eq.wk.iffMp Prf.hyp0)))

end LeanProofs.IPRA.Analysis.GaussianRationalPivotRowBasis
