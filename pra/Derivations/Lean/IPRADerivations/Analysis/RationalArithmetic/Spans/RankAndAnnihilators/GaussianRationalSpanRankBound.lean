import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRankRowBound
import IPRADerivations.Analysis.RationalArithmetic.Spans.Pivoting.GaussianRationalPivotColumnRestriction
import IPRADerivations.Analysis.RationalArithmetic.Spans.Membership.GaussianRationalOriginalSpanMembership

/-!
# A given spanning table bounds the computed rank

Restrict the spanning table to the computed pivot columns of the
original table. If those columns outnumber the spanning rows, this
restriction has a nonzero null vector. Its zero extension annihilates
the spanning rows and therefore the original rows. The delta entries
in the reduced pivot columns force every retained coordinate to be
zero, contradicting the checked null-vector certificate.
-/

namespace LeanProofs.IPRA.Analysis.GaussianRationalSpanRankBound

open_ipra exports
open GaussianRationalHorner (qzero)
open GaussianRationalPivotColumnRestriction (retainedCount retained_count retained_column_marked
  restrictColumns restricted_shape scatter scatter_unmarked scatter_retained restricted_dot)
open GaussianRationalPivotHistoryCount (marked_zero)
open GaussianRationalRankNullityCriterion (rank finalHistory finalMatrix tag_row_bound
  marked_dot_of_unmarked_zero zeroVector zero_nonzero_absurd)
open GaussianRationalRowElimination (shape rowDot nullRows null_at dot_body_at)
open GaussianRationalRowSpan (vectorDot vector_dot_term)
open GaussianSuperellipticSubspaceFromSpan (hasCoefficients subst_hasCoefficients span_dot_zero)
open GaussianTranslatedNonconstant (recode recode_congr)
open GaussianRationalFreeColumnVector (pivotRow)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (sel_spec)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Each actual row of the original table has a coefficient vector in the spanning rows. -/
def rowsInSpan (A B M R N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift M) ⟶
    hasCoefficients (Syn.shift B) (Syn.shift R) (Syn.shift N) (entry (Syn.shift A) (var 0)))

ipra_subst rowsInSpan [subst_hasCoefficients, subst_entry, Syn.subst_shift, Syn.shift_subst]

theorem rows_in_span_at (A B M R N i : PTm n) (h : Γ ⊢[PRAAx] rowsInSpan A B M R N)
    (hi : Γ ⊢[PRAAx] lt i M) : Γ ⊢[PRAAx] hasCoefficients B R N (entry A i) := by
  ipra_elim h at i with [hi] using [rowsInSpan]

private theorem row_dot_as_vector_dot (A N C i : PTm n) :
    Γ ⊢[PRAAx] rowDot A N C i ≐ vectorDot N (entry A i) C := by
  unfold vectorDot rowDot
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hj]
  exact (dot_body_at _ _ _ (var 0)).eqTrans (vector_dot_term _ _ (var 0)).eqSymm

/-- Every vector annihilating the spanning rows annihilates the original rows. -/
theorem null_of_rows_in_span (A B M R N C : PTm n)
    (h : Γ ⊢[PRAAx] rowsInSpan A B M R N) (null : Γ ⊢[PRAAx] nullRows B R N C) :
    Γ ⊢[PRAAx] nullRows A M N C := by
  ipra_enter [hi] with [h, null]
  exact (row_dot_as_vector_dot _ _ _ (var 0)).eqTrans
    (span_dot_zero _ _ _ _ _ (rows_in_span_at _ _ _ _ _ (var 0) h hi) null)

private theorem null_scatter (B R N H C : PTm n)
    (h : Γ ⊢[PRAAx] nullRows (restrictColumns B R N H) R (retainedCount H N) C) :
    Γ ⊢[PRAAx] nullRows B R N (scatter H N C) := by
  ipra_enter [hi] with [h]
  exact (restricted_dot _ _ _ _ _ (var 0) hi).eqSymm.eqTrans (null_at _ _ _ _ (var 0) h hi)

private theorem pivot_dot_scatter (A M N C j : PTm n) (hA : Γ ⊢[PRAAx] shape A M N)
    (hj : Γ ⊢[PRAAx] lt j N) (mark : Γ ⊢[PRAAx] neg (entry (finalHistory A M N) j ≐ zero)) :
    Γ ⊢[PRAAx] rowDot (finalMatrix A M N) N (scatter (finalHistory A M N) N C) (pivotRow (finalHistory A M N) j) ≐
      recode (entry (scatter (finalHistory A M N) N C) j) := by
  refine marked_dot_of_unmarked_zero A M N (scatter (finalHistory A M N) N C) j hA ?_ hj mark
  ipra_enter [hk, hz]
  exact (recode_congr (scatter_unmarked _ _ _ (var 0) hk (marked_zero _ _ hz))).eqTrans
    (GaussianTranslatedNonconstant.recode_eq qzero GaussianRationalSyntheticDivision.qzero_canonical)

private theorem retained_zero (A M N C : PTm n) (hA : Γ ⊢[PRAAx] shape A M N)
    (h : Γ ⊢[PRAAx] nullRows A M N (scatter (finalHistory A M N) N C)) :
    Γ ⊢[PRAAx] zeroVector C (retainedCount (finalHistory A M N) N) := by
  ipra_enter [hk] with [hA, h]
  have hj := (sel_spec GaussianRationalPivotHistoryCount.markedBody hk).andE₁
  have mark := retained_column_marked _ _ (var 0) hk
  have reduced := (GaussianRationalEliminationLoop.final_null_equivalence _ _ _ _ hA).iffMp h
  exact (recode_congr (scatter_retained _ _ _ (var 0) hk)).eqSymm.eqTrans
    ((pivot_dot_scatter _ _ _ _ _ hA hj mark).eqSymm.eqTrans
      (null_at _ _ _ _ _ reduced (tag_row_bound _ _ _ _ hj mark)))

/-- Every right null vector of `B` is a right null vector of `A`. -/
def nullInclusion (A B M R N : PTm n) : Fm PTm n :=
  .all (nullRows (Syn.shift B) (Syn.shift R) (Syn.shift N) (var 0) ⟶
    nullRows (Syn.shift A) (Syn.shift M) (Syn.shift N) (var 0))

/-- Kernel inclusion gives a computed rank bound by the row count of the other table. -/
theorem rank_le_of_null_inclusion (A B M R N : PTm n)
    (hA : Γ ⊢[PRAAx] shape A M N) (hNull : Γ ⊢[PRAAx] nullInclusion A B M R N) :
    Γ ⊢[PRAAx] le (rank A M N) R := by
  refine .orE (lt_or_le R (rank A M N)) ?_ Prf.hyp0
  let Δ := lt R (rank A M N) :: Γ
  let H := finalHistory A M N
  let K := retainedCount H N
  let T := restrictColumns B R N H
  let C := GaussianRationalAnnihilatorVector.run T R K
  have more : Δ ⊢[PRAAx] lt R K := lt_congr (.eqRefl _) (retained_count H N).eqSymm Prf.hyp0
  have deficit := le_trans (Order.succ_le_succ (GaussianRationalRankRowBound.rank_le_rows (Γ := Δ) T R K)) more
  have cert := GaussianRationalAnnihilatorVector.returned_certificate (Γ := Δ) T R K
    (.andI (restricted_shape B R N H) deficit)
  have nullB := null_scatter B R N H C cert.andE₂.andE₂
  have nullA : Δ ⊢[PRAAx] nullRows A M N (scatter H N C) := by
    ipra_elim hNull.wk at (scatter H N C) with [nullB] using [nullInclusion]
  exact .botE _ (zero_nonzero_absurd C K (retained_zero A M N C hA.wk nullA) cert.andE₂.andE₁)

/-- If every row is in the span of an R-row table, the computed rank is at most R. -/
theorem rank_le_spanning_rows (A B M R N : PTm n)
    (hA : Γ ⊢[PRAAx] shape A M N) (hSpan : Γ ⊢[PRAAx] rowsInSpan A B M R N) :
    Γ ⊢[PRAAx] le (rank A M N) R := by
  refine rank_le_of_null_inclusion A B M R N hA ?_
  ipra_enter [hNull] with [hSpan]
  exact null_of_rows_in_span _ _ _ _ _ (var 0) hSpan hNull

/-- Exact acceptance of every row by the computed span-membership test supplies the rank bound. -/
theorem rank_le_spanning_rows_of_tests (A B M R N : PTm n)
    (hA : Γ ⊢[PRAAx] shape A M N)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      GaussianRationalOriginalSpanMembership.test (Syn.shift B) (Syn.shift R) (Syn.shift N)
        (entry (Syn.shift A) (var 0)) ≐ one)) :
    Γ ⊢[PRAAx] le (rank A M N) R :=
  rank_le_spanning_rows A B M R N hA (.allI (.impI
    (GaussianRationalOriginalSpanMembership.accepted_hasCoefficients (Syn.shift B) (Syn.shift R)
      (Syn.shift N) (entry (Syn.shift A) (var 0)) (.impE h.allOpen.wk Prf.hyp0))))

theorem actual_rank_le_spanning_rows_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (shape (var 0) (var 2) (var 4) ⟶ rowsInSpan (var 0) (var 1) (var 2) (var 3) (var 4) ⟶
      le (rank (var 0) (var 2) (var 4)) (var 3)) :=
  closeUniv 5 (.impI (.impI (rank_le_spanning_rows _ _ _ _ _ Prf.hyp1 Prf.hyp0)))

/-- The original columns at the computed pivots are independent.
The same scatter operation used for the span bound takes a dependence
on these columns to a null vector supported on pivot positions. -/
theorem retained_full_rank (A M N : PTm n) (hA : Γ ⊢[PRAAx] shape A M N) :
    let H := finalHistory A M N
    let K := retainedCount H N
    Γ ⊢[PRAAx] rank (restrictColumns A M N H) M K ≐ K := by
  intro H K
  let B := restrictColumns A M N H
  refine .orE (lt_or_eq_of_le (GaussianRationalRankNullityCriterion.rank_bound B M K)) ?_ Prf.hyp0
  have cert := GaussianRationalAnnihilatorVector.returned_certificate (Γ := lt (rank B M K) K :: Γ)
    B M K (.andI (restricted_shape A M N H) Prf.hyp0)
  have h := null_scatter A M N H _ cert.andE₂.andE₂
  exact .botE _ (zero_nonzero_absurd _ K (retained_zero A M N _ hA.wk h) cert.andE₂.andE₁)

#print axioms retained_full_rank

end LeanProofs.IPRA.Analysis.GaussianRationalSpanRankBound
