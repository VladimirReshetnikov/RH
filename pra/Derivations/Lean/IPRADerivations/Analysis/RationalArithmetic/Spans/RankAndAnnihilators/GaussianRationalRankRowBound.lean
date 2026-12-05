import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRankNullityCriterion
import IPRADerivations.Foundations.InjectionCount

/-!
# Row-count bound for computed Gaussian rational rank

Each marked pivot column has a distinct positive row tag bounded by
the original number of rows. Count those tags with the finite injection
theorem. In particular, a rectangular table with more columns than
rows has a checked nonzero null-vector certificate.
-/

namespace LeanProofs.IPRA.Analysis.GaussianRationalRankRowBound

open_ipra exports
open GaussianRationalRankNullityCriterion
  (rank finalHistory subst_finalHistory positive_tag_row hasNonzeroNull deficit_has_nonzero_null)
open GaussianRationalRowElimination (shape)
open GaussianRationalPivotHistoryCount
  (count markedBit markedBody marked_body_at subst_markedBit marked_cases marked_zero)
open GaussianRationalEliminationTagProfile (equal_tags_unique)
open GaussianRationalFreeColumnVector (pivotRow subst_pivotRow)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.InjectionCount
  (coll viol clB rowCB vB inst2_clB inst2_rowCB inst2_vB injection_count)
open LeanProofs.IPRA.Signum (sg_zero sg_succ)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def rowB : PTm 2 := pivotRow (var 1) (var 0)

private theorem row_at (H i : PTm n) : inst2 rowB i H = pivotRow H i := by
  simp [rowB, inst2, subst_pivotRow]

private theorem raw_nonzero (H i : PTm n) (h : Γ ⊢[PRAAx] neg (markedBit H i ≐ zero)) :
    Γ ⊢[PRAAx] neg (entry H i ≐ zero) :=
  .impI (.impE h.wk (marked_zero H i Prf.hyp0))

private theorem no_tag_collision (A R N : PTm n) {i j : PTm n}
    (hi : Γ ⊢[PRAAx] lt i j) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] inst2 (clB markedBody rowB) i (pairT j (finalHistory A R N)) ≐ zero := by
  let H := finalHistory A R N
  let a := markedBit H i
  let b := markedBit H j
  change Γ ⊢[PRAAx] inst2 (clB markedBody rowB) i (pairT j H) ≐ zero
  rw [inst2_clB]
  refine (congrMul (congrMul
      (Common.congrSg (congrInst2 markedBody (.eqRefl _) (snd_pair _ _)))
      (Common.congrSg (congrInst2 markedBody (fst_pair _ _) (snd_pair _ _))))
    (Common.congrEqb (congrInst2 rowB (.eqRefl _) (snd_pair _ _))
      (congrInst2 rowB (fst_pair _ _) (snd_pair _ _)))).eqTrans ?_
  rw [marked_body_at, marked_body_at, row_at, row_at]
  refine .orE (eq_or_ne a zero) ?_ ?_
  · exact mul_eq_zero_of_left (mul_eq_zero_of_left ((Common.congrSg Prf.hyp0).eqTrans sg_zero))
  refine .orE (eq_or_ne b zero) ?_ ?_
  · exact mul_eq_zero_of_left (mul_eq_zero_of_right ((Common.congrSg Prf.hyp0).eqTrans sg_zero))
  let Δ := neg (b ≐ zero) :: neg (a ≐ zero) :: Γ
  have ha : Δ ⊢[PRAAx] neg (entry H i ≐ zero) := raw_nonzero H i Prf.hyp1
  have hb : Δ ⊢[PRAAx] neg (entry H j ≐ zero) := raw_nonzero H j Prf.hyp0
  have ui := positive_tag_row H i ha
  have uj := positive_tag_row H j hb
  have distinct : Δ ⊢[PRAAx] neg (pivotRow H i ≐ pivotRow H j) := by
    refine .impI (.impE (Common.ne_of_lt hi.wk.wk.wk) ?_)
    have tags : _ :: Δ ⊢[PRAAx] entry H i ≐ entry H j :=
      ui.wk.eqTrans ((congrSucc Prf.hyp0).eqTrans uj.wk.eqSymm)
    exact equal_tags_unique A R N N i j (lt_of_lt_of_le hi.wk.wk.wk (le_of_lt hj.wk.wk.wk))
      hj.wk.wk.wk ha.wk tags
  exact mul_eq_zero_of_right (eqb_of_ne distinct)

private theorem no_tag_escape (A R N : PTm n) {i : PTm n} (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] inst2 (vB markedBody rowB) i (pairT R (finalHistory A R N)) ≐ zero := by
  let H := finalHistory A R N
  change Γ ⊢[PRAAx] inst2 (vB markedBody rowB) i (pairT R H) ≐ zero
  rw [inst2_vB]
  refine (congrMul (Common.congrSg (congrInst2 markedBody (.eqRefl _) (snd_pair _ _)))
    (congrMonus (.eqRefl _) (congrMonus (fst_pair _ _) (congrInst2 rowB (.eqRefl _) (snd_pair _ _))))).eqTrans ?_
  rw [marked_body_at, row_at]
  refine .orE (eq_or_ne (markedBit H i) zero) ?_ ?_
  · exact mul_eq_zero_of_left ((Common.congrSg Prf.hyp0).eqTrans sg_zero)
  have h := raw_nonzero H i (show _ :: Γ ⊢[PRAAx] neg (markedBit H i ≐ zero) from Prf.hyp0)
  exact mul_eq_zero_of_right (Common.one_le_monus_of_lt _ _
    (GaussianRationalRankNullityCriterion.tag_row_bound A R N i hi.wk h))

private theorem count_marked_tags (H N : PTm n) :
    Γ ⊢[PRAAx] count H N ≐ ap2 (sumF (Foundations.InjectionCount.sgB markedBody)) N H := by
  refine sum_congr_bounded markedBody (Foundations.InjectionCount.sgB markedBody) H H N ?_
  ipra_enter [_hi] using [Foundations.InjectionCount.inst2_sgB, marked_body_at]
  refine .orE (marked_cases (Syn.shift H) (var 0)) ?_ ?_
  · exact Prf.hyp0.eqTrans (((Common.congrSg Prf.hyp0).eqTrans sg_zero).eqSymm)
  · exact Prf.hyp0.eqTrans (((Common.congrSg Prf.hyp0).eqTrans (sg_succ zero)).eqSymm)

/-- The computed rank is bounded by the actual number of rows. -/
theorem rank_le_rows (A R N : PTm n) : Γ ⊢[PRAAx] le (rank A R N) R := by
  let H := finalHistory A R N
  refine le_congr (count_marked_tags H N).eqSymm (.eqRefl _) (injection_count markedBody rowB ?_ ?_)
  · refine sum_zero_of_bounded (rowCB markedBody rowB) H N ?_
    ipra_enter [hj] using [H, inst2_rowCB]
    refine sum_zero_of_bounded (clB markedBody rowB) _ (var 0) ?_
    ipra_enter [hi] with [hj]
    exact no_tag_collision _ _ _ hi hj
  · refine sum_zero_of_bounded (vB markedBody rowB) (pairT R H) N ?_
    ipra_enter [hi] using [H]
    exact no_tag_escape _ _ _ hi

/-- Fewer rows than columns gives a nonzero null vector for the actual rectangular table. -/
theorem fewer_rows_has_nonzero_null (A R N : PTm n) (hA : Γ ⊢[PRAAx] shape A R N)
    (hr : Γ ⊢[PRAAx] lt R N) : Γ ⊢[PRAAx] hasNonzeroNull A R N :=
  deficit_has_nonzero_null A R N hA (le_trans (Order.succ_le_succ (rank_le_rows A R N)) hr)

end LeanProofs.IPRA.Analysis.GaussianRationalRankRowBound
