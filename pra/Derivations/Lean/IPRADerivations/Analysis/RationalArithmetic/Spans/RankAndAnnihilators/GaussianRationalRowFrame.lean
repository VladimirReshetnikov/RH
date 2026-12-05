import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalProperSpanWitness
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRankNullityCriterion
import IPRADerivations.Foundations.FilteredEnumerationCode
import IPRADerivations.Foundations.FiniteFiberGrouping

/-!
# Completing Gaussian rational rows to a frame

Keep the original rows in order and append the standard coordinate rows
at the unmarked columns of their actual pivot history. The appended rows
force a right null vector to vanish at unmarked coordinates. The reduced
pivot columns then force vanishing at every remaining coordinate.
-/

namespace LeanProofs.IPRA.Analysis.GaussianRationalRowFrame

open_ipra exports
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (delta)
open GaussianRationalHorner (qzero)
open GaussianRationalPivotHistoryCount (count_partition zeroBody zeroCount zero_body_at)
open GaussianRationalProperSpanWitness (unit subst_unit unit_length unit_lookup unit_dot)
open GaussianRationalRankNullityCriterion (rank subst_rank rank_bound finalHistory subst_finalHistory finalMatrix subst_finalMatrix
  marked_cell tag_row_bound reader reader_at marked_dot_of_unmarked_zero zeroVector zero_nonzero_absurd hasNonzeroNull has_nonzero_null_implies_deficit)
open GaussianRationalRowElimination (shape subst_shape rowDot dotBody dotData dot_body_at subst_dotData
  nullRows subst_nullRows null_at)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_left qmul_recode_right)
open GaussianRationalFreeColumnVector (pivotRow subst_pivotRow)
open GaussianTranslatedNonconstant (recode subst_recode recode_congr)
open GaussianRationalMonicReduction (singleton singleton_lookup)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (eq_of_eqb_ne)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (sel sel_spec sel_rank rank_lt_size)
open LeanProofs.IPRA.Foundations.FilteredEnumerationCode (subst_sel sel_congr)
open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero inst2_sgB)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_length sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition
  (length subst_length entry_congr append subst_append append_length append_left append_right)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

variable {n : ℕ} {Γ : List (Fm PTm n)}

abbrev freeCount (A N V : PTm n) : PTm n := Foundations.FilteredEnumeration.rank zeroBody V (finalHistory A N V)
abbrev freeIndex (A N V k : PTm n) : PTm n := sel zeroBody k V (finalHistory A N V)

theorem free_count (A N V : PTm n) : Γ ⊢[PRAAx] freeCount A N V ≐ zeroCount (finalHistory A N V) V := by
  unfold freeCount Foundations.FilteredEnumeration.rank zeroCount
  refine sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  rw [inst2_sgB, zero_body_at]
  exact Foundations.FiniteFiberGrouping.sg_eqb _ _

theorem free_index_spec (A N V k : PTm n) (hk : Γ ⊢[PRAAx] lt k (freeCount A N V)) :
    Γ ⊢[PRAAx] lt (freeIndex A N V k) V ⋏ (entry (finalHistory A N V) (freeIndex A N V k) ≐ zero) := by
  have chosen := sel_spec zeroBody hk
  have kept := chosen.andE₂.andE₁
  rw [zero_body_at] at kept
  exact .andI chosen.andE₁ (eq_of_eqb_ne kept)

private theorem locate_free_index (A N V j : PTm n)
    (hj : Γ ⊢[PRAAx] lt j V) (hz : Γ ⊢[PRAAx] entry (finalHistory A N V) j ≐ zero) :
    let k := Foundations.FilteredEnumeration.rank zeroBody j (finalHistory A N V)
    Γ ⊢[PRAAx] lt k (freeCount A N V) ⋏ (freeIndex A N V k ≐ j) := by
  have bit : Γ ⊢[PRAAx] inst2 zeroBody j (finalHistory A N V) ≐ one := by
    rw [zero_body_at]
    exact eqb_of_eq hz
  have present : Γ ⊢[PRAAx] neg (inst2 zeroBody j (finalHistory A N V) ≐ zero) :=
    .impI (one_ne_zero _ (bit.wk.eqSymm.eqTrans Prf.hyp0))
  exact .andI (rank_lt_size zeroBody hj present) (sel_rank zeroBody hj present)

private def freeRowBody : PTm 2 :=
  unit (fstT (var 1)) (sel zeroBody (var 0) (fstT (var 1)) (sndT (var 1)))
private def freeRows (A N V : PTm n) : PTm n :=
  sequence freeRowBody (freeCount A N V) (pairT V (finalHistory A N V))

ipra_subst freeRows [subst_sequence, subst_finalHistory, subst_ap2, subst_pairT]

/-- Append one standard coordinate row for each unmarked column. -/
def frame (A N V : PTm n) : PTm n := append A (freeRows A N V)

ipra_subst frame [subst_append, subst_freeRows]

private theorem free_rows_length (A N V : PTm n) :
    Γ ⊢[PRAAx] length (freeRows A N V) ≐ freeCount A N V :=
  sequence_length _ _ _

private theorem free_row_at (A N V k : PTm n) (hk : Γ ⊢[PRAAx] lt k (freeCount A N V)) :
    Γ ⊢[PRAAx] entry (freeRows A N V) k ≐ unit V (freeIndex A N V k) := by
  refine (sequence_decode freeRowBody hk).eqTrans ?_
  let H := finalHistory A N V
  change Γ ⊢[PRAAx] Syn.subst ![k, pairT V H] freeRowBody ≐ _
  simp only [freeRowBody, subst_unit, subst_sel, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (unit (var 0) (var 1) : PTm 2) with
    [fst_pair V H, sel_congr zeroBody (.eqRefl k) (fst_pair V H) (snd_pair V H)] using [subst_unit]

/-- The original rows are retained with their literal sequence codes. -/
theorem frame_original_row (A N V i : PTm n)
    (hLen : Γ ⊢[PRAAx] length A ≐ N) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (frame A N V) i ≐ entry A i :=
  append_left (lt_congr (.eqRefl _) hLen.eqSymm hi)

/-- The row at each appended position is the actual standard coordinate vector. -/
theorem frame_coordinate_row (A N V k : PTm n)
    (hLen : Γ ⊢[PRAAx] length A ≐ N) (hk : Γ ⊢[PRAAx] lt k (freeCount A N V)) :
    Γ ⊢[PRAAx] entry (frame A N V) (N + k) ≐ unit V (freeIndex A N V k) := by
  have shiftIndex := entry_congr (Γ := Γ) (.eqRefl (frame A N V)) (congrAdd hLen.eqSymm (.eqRefl k))
  exact shiftIndex.eqTrans ((append_right (lt_congr (.eqRefl _) (free_rows_length A N V).eqSymm hk)).eqTrans
    (free_row_at A N V k hk))

theorem frame_original_cell (A N V i j : PTm n)
    (hLen : Γ ⊢[PRAAx] length A ≐ N) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] cell (frame A N V) i j ≐ cell A i j :=
  entry_congr (frame_original_row A N V i hLen hi) (.eqRefl j)

theorem frame_coordinate_cell (A N V k j : PTm n)
    (hLen : Γ ⊢[PRAAx] length A ≐ N) (hk : Γ ⊢[PRAAx] lt k (freeCount A N V)) (hj : Γ ⊢[PRAAx] lt j V) :
    Γ ⊢[PRAAx] cell (frame A N V) (N + k) j ≐ delta (freeIndex A N V k) j :=
  (entry_congr (frame_coordinate_row A N V k hLen hk) (.eqRefl j)).eqTrans (unit_lookup _ _ _ hj)

theorem frame_length (A N V : PTm n) (hLen : Γ ⊢[PRAAx] length A ≐ N) :
    Γ ⊢[PRAAx] length (frame A N V) ≐ N + freeCount A N V :=
  (append_length _ _).eqTrans (congrAdd hLen (free_rows_length A N V))

private theorem frame_count_eq (A N V : PTm n) (hRank : Γ ⊢[PRAAx] rank A N V ≐ N) :
    Γ ⊢[PRAAx] N + freeCount A N V ≐ V :=
  (congrAdd hRank.eqSymm (free_count A N V)).eqTrans (count_partition (finalHistory A N V) V)

private theorem row_length_at (A N V i : PTm n) (hA : Γ ⊢[PRAAx] shape A N V)
    (hi : Γ ⊢[PRAAx] lt i N) : Γ ⊢[PRAAx] length (entry A i) ≐ V := by
  ipra_elim hA.andE₂ at i with [hi]

private theorem suffix_index_lt {a i d : PTm n} (ha : Γ ⊢[PRAAx] le a i) (hi : Γ ⊢[PRAAx] lt i (a + d)) :
    Γ ⊢[PRAAx] lt (monus i a) d := by
  have expanded := lt_congr ((eq_add_of_le ha).eqTrans (add_comm _ _)) (add_comm _ _) hi
  exact le_of_add_le_add_right (c := a) (le_congr (succ_add _ _).eqSymm (.eqRefl _) expanded)

/-- Full original row rank makes the appended frame an actual square table. -/
theorem frame_square_shape (A N V : PTm n) (hA : Γ ⊢[PRAAx] shape A N V)
    (hRank : Γ ⊢[PRAAx] rank A N V ≐ N) : Γ ⊢[PRAAx] shape (frame A N V) V V := by
  have width := frame_count_eq A N V hRank
  refine .andI ((frame_length A N V hA.andE₁).eqTrans width) ?_
  ipra_enter [hi] with [hA, width]
  refine .orE (lt_or_le (var 0) (Syn.shift N)) ?_ ?_
  · exact (congrFst (frame_original_row _ _ _ _ hA.wk.andE₁ Prf.hyp0)).eqTrans
      (row_length_at _ _ _ _ hA.wk Prf.hyp0)
  · have hk := suffix_index_lt Prf.hyp0 (lt_congr (.eqRefl _) width.wk.eqSymm hi.wk)
    exact (congrFst ((entry_congr (.eqRefl _) (eq_add_of_le Prf.hyp0)).eqTrans
      (frame_coordinate_row _ _ _ _ hA.wk.andE₁ hk))).eqTrans (unit_length _ _)

private theorem row_dot_same_row (A B V C i j : PTm n) (read : Γ ⊢[PRAAx] entry A i ≐ entry B j) :
    Γ ⊢[PRAAx] rowDot A V C i ≐ rowDot B V C j := by
  unfold rowDot
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hk] with [read]
  exact (dot_body_at _ _ _ (var 0)).eqTrans
    ((qmul_congr (entry_congr read (.eqRefl _)) (.eqRefl _)).eqTrans (dot_body_at _ _ _ _).eqSymm)

private theorem frame_null_original (A N V C : PTm n) (hA : Γ ⊢[PRAAx] shape A N V)
    (hRank : Γ ⊢[PRAAx] rank A N V ≐ N) (h : Γ ⊢[PRAAx] nullRows (frame A N V) V V C) :
    Γ ⊢[PRAAx] nullRows A N V C := by
  have bound := le_congr hRank (.eqRefl _) (rank_bound A N V)
  ipra_enter [hi] with [hLen := hA.andE₁, h, bound]
  exact (row_dot_same_row _ _ _ _ _ _ (frame_original_row _ _ _ _ hLen hi).eqSymm).eqTrans
    (null_at _ _ _ _ _ h (lt_of_lt_of_le hi bound))

private theorem frame_null_free_at (A N V C j : PTm n) (hA : Γ ⊢[PRAAx] shape A N V)
    (hRank : Γ ⊢[PRAAx] rank A N V ≐ N) (h : Γ ⊢[PRAAx] nullRows (frame A N V) V V C)
    (hj : Γ ⊢[PRAAx] lt j V) (hz : Γ ⊢[PRAAx] entry (finalHistory A N V) j ≐ zero) :
    Γ ⊢[PRAAx] recode (entry C j) ≐ qzero := by
  let k := Foundations.FilteredEnumeration.rank zeroBody j (finalHistory A N V)
  let s := freeIndex A N V k
  have located := locate_free_index A N V j hj hz
  have hk : Γ ⊢[PRAAx] lt k (freeCount A N V) := located.andE₁
  have inside := lt_congr (.eqRefl _) (frame_count_eq A N V hRank) (add_lt_left N hk)
  have sBound := (free_index_spec A N V k hk).andE₁
  have original := frame_coordinate_row A N V k hA.andE₁ hk
  have same := row_dot_same_row (frame A N V) (singleton (unit V s)) V C (N + k) zero
    (original.eqTrans (singleton_lookup _).eqSymm)
  have selects := (same.eqTrans (unit_dot V s C sBound)).eqTrans (recode_congr (entry_congr (.eqRefl _) located.andE₂))
  exact selects.eqSymm.eqTrans (null_at (frame A N V) V V C (N + k) h inside)

/-- The vector is zero as a field value at each unmarked column. -/
def zeroOnFree (A N V C : PTm n) : Fm PTm n := .all (lt (var 0) (Syn.shift V) ⟶
  entry (finalHistory (Syn.shift A) (Syn.shift N) (Syn.shift V)) (var 0) ≐ zero ⟶
  recode (entry (Syn.shift C) (var 0)) ≐ qzero)

ipra_subst zeroOnFree [subst_finalHistory, subst_entry, subst_recode, Syn.subst_shift, Syn.shift_subst]

private theorem zero_on_free_at (A N V C j : PTm n)
    (h : Γ ⊢[PRAAx] zeroOnFree A N V C) (hj : Γ ⊢[PRAAx] lt j V)
    (hz : Γ ⊢[PRAAx] entry (finalHistory A N V) j ≐ zero) : Γ ⊢[PRAAx] recode (entry C j) ≐ qzero := by
  ipra_elim h at j with [hj, hz] using [zeroOnFree]

private theorem frame_null_free (A N V C : PTm n) (hA : Γ ⊢[PRAAx] shape A N V)
    (hRank : Γ ⊢[PRAAx] rank A N V ≐ N) (h : Γ ⊢[PRAAx] nullRows (frame A N V) V V C) :
    Γ ⊢[PRAAx] zeroOnFree A N V C := by
  ipra_enter [hj, hz] with [hA, hRank, h]
  exact frame_null_free_at _ _ _ _ (var 0) hA hRank h hj hz

/-- When all free coordinates vanish, a marked pivot row reads the corresponding coordinate. -/
theorem marked_dot_of_free_zero (A N V C j : PTm n) (hA : Γ ⊢[PRAAx] shape A N V)
    (hFree : Γ ⊢[PRAAx] zeroOnFree A N V C)
    (hj : Γ ⊢[PRAAx] lt j V) (mark : Γ ⊢[PRAAx] neg (entry (finalHistory A N V) j ≐ zero)) :
    Γ ⊢[PRAAx] rowDot (finalMatrix A N V) V C (pivotRow (finalHistory A N V) j) ≐ recode (entry C j) :=
  marked_dot_of_unmarked_zero A N V C j hA hFree hj mark

/-- Every vector in the right kernel of the actual square frame vanishes as a field vector. -/
theorem frame_null_zero (A N V C : PTm n) (hA : Γ ⊢[PRAAx] shape A N V)
    (hRank : Γ ⊢[PRAAx] rank A N V ≐ N) (h : Γ ⊢[PRAAx] nullRows (frame A N V) V V C) :
    Γ ⊢[PRAAx] zeroVector C V := by
  have free := frame_null_free A N V C hA hRank h
  have reduced := (GaussianRationalEliminationLoop.final_null_equivalence A N V C hA).iffMp
    (frame_null_original A N V C hA hRank h)
  ipra_enter [hj] with [hA, free, reduced]
  refine .orE (eq_or_ne (entry (finalHistory (Syn.shift A) (Syn.shift N) (Syn.shift V)) (var 0)) zero)
    (zero_on_free_at _ _ _ _ _ free.wk hj.wk Prf.hyp0) ?_
  exact (marked_dot_of_free_zero _ _ _ _ _ hA.wk free.wk hj.wk Prf.hyp0).eqSymm.eqTrans
    (null_at _ _ _ _ _ reduced.wk (tag_row_bound _ _ _ _ hj.wk Prf.hyp0))

/-- The square frame has full computed rank. -/
theorem frame_rank (A N V : PTm n) (hA : Γ ⊢[PRAAx] shape A N V)
    (hRank : Γ ⊢[PRAAx] rank A N V ≐ N) : Γ ⊢[PRAAx] rank (frame A N V) V V ≐ V := by
  let F := frame A N V
  refine .orE (lt_or_eq_of_le (rank_bound F V V)) ?_ Prf.hyp0
  let Δ := lt (rank F V V) V :: Γ
  let C := GaussianRationalAnnihilatorVector.run F V V
  have cert := GaussianRationalAnnihilatorVector.returned_certificate (Γ := Δ) F V V
    (.andI (frame_square_shape A N V hA.wk hRank.wk) Prf.hyp0)
  exact .botE _ (zero_nonzero_absurd C V (frame_null_zero A N V C hA.wk hRank.wk cert.andE₂.andE₂) cert.andE₂.andE₁)

theorem frame_trivial_kernel (A N V : PTm n) (hA : Γ ⊢[PRAAx] shape A N V)
    (hRank : Γ ⊢[PRAAx] rank A N V ≐ N) : Γ ⊢[PRAAx] neg (hasNonzeroNull (frame A N V) V V) := by
  have square := frame_square_shape A N V hA hRank
  have full := frame_rank A N V hA hRank
  refine .impI (lt_irrefl V Fm.bot (lt_congr full.wk (.eqRefl _) ?_))
  exact has_nonzero_null_implies_deficit _ _ _ square.wk Prf.hyp0

theorem actual_frame_rank_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
    (shape (var 0) (var 1) (var 2) ⟶ rank (var 0) (var 1) (var 2) ≐ var 1 ⟶
      rank (frame (var 0) (var 1) (var 2)) (var 2) (var 2) ≐ var 2) :=
  closeUniv 3 (.impI (.impI (frame_rank _ _ _ Prf.hyp1 Prf.hyp0)))

end LeanProofs.IPRA.Analysis.GaussianRationalRowFrame
