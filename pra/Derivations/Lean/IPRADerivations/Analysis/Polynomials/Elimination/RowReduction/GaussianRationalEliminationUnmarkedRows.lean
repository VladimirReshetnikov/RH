import IPRADerivations.Core.BinderTactics
import IPRADerivations.Analysis.Polynomials.Elimination.RowReduction.GaussianRationalEliminationLoop
import IPRADerivations.Analysis.Polynomials.Elimination.RowReduction.GaussianRationalEliminationZeroColumn

/-!
# Zero entries in unmarked rows of the elimination prefix

At each computed prefix, an unmarked row has field value zero in
every processed column. The proof treats the new column by the actual
pivot scan and keeps earlier columns by the selected row's zero values.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalEliminationUnmarkedRows

open_ipra
open GaussianRationalHorner (qzero)
open GaussianRationalRowElimination (pivot shape)
open GaussianRationalEliminationLoop (matrix history matrix_succ matrix_shape history_previous history_pivot)
open GaussianRationalPivotSearch (unmarked unmarked_at flag flag_cases selected selected_correct next next_failure
  failed_unmarked_zero next_pivot_zero)
open GaussianTranslatedNonconstant (recode_congr recode_eq)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def zeroRows (E H R c : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift R) ⟶ unmarked (Syn.shift H) (Syn.shift c) (var 0) ⟶ .all
    (lt (var 0) (Syn.shift (Syn.shift c)) ⟶
      pivot (Syn.shift (Syn.shift E)) (Syn.shift (var 0)) (var 0) ≐ qzero))

def unmarkedSyntax (H c r : PTm n) : BFm n := .all c
  (.not (.eq (entry (Syn.shift H) (var 0)) (succ (Syn.shift r))))

def zeroRowsSyntax (E H R c : PTm n) : BFm n := .all R
  (.imp (unmarkedSyntax (Syn.shift H) (Syn.shift c) (var 0))
    (.all (Syn.shift c) (.eq
      (pivot (Syn.shift (Syn.shift E)) (Syn.shift (var 0)) (var 0)) qzero)))

theorem zero_rows_formula (E H R c : PTm n) : formula (zeroRowsSyntax E H R c) = zeroRows E H R c := rfl

ipra_subst zeroRows [Syn.subst_shift, Syn.shift_subst]

theorem row_zero_at (E H R c r j : PTm n) (h : Γ ⊢[PRAAx] zeroRows E H R c) (hr : Γ ⊢[PRAAx] lt r R)
    (hu : Γ ⊢[PRAAx] unmarked H c r) (hj : Γ ⊢[PRAAx] lt j c) : Γ ⊢[PRAAx] pivot E r j ≐ qzero := by
  have all : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift c) ⟶ pivot (Syn.shift E) (Syn.shift r) (var 0) ≐ qzero) := by
    ipra_elim h at r with [hr, hu] using [zeroRows, Foundations.BoundedFormulas.subst_up_shift']
  ipra_elim all at j with [hj]

theorem unmarked_before (A R N c r : PTm n) (h : Γ ⊢[PRAAx] unmarked (history A R N (succ c)) (succ c) r) :
    Γ ⊢[PRAAx] unmarked (history A R N c) c r := by
  unfold unmarked
  ipra_enter [hj, heq] with [h]
  exact (unmarked_at _ _ _ _ h (le_trans hj (le_succ_self _))).impE ((history_previous _ _ _ _ (var 0) hj).eqTrans heq)

theorem pivot_congr_matrix {E E' : PTm n} (h : Γ ⊢[PRAAx] E ≐ E') (r j : PTm n) :
    Γ ⊢[PRAAx] pivot E r j ≐ pivot E' r j :=
  recode_congr (entry_congr (entry_congr h (.eqRefl r)) (.eqRefl j))

theorem advanced_zero_at (A R N c r j : PTm n) (hA : Γ ⊢[PRAAx] shape A R N)
    (hc : Γ ⊢[PRAAx] lt c N) (hr : Γ ⊢[PRAAx] lt r R)
    (hu : Γ ⊢[PRAAx] unmarked (history A R N (succ c)) (succ c) r) (hj : Γ ⊢[PRAAx] lt j (succ c))
    (h : Γ ⊢[PRAAx] zeroRows (matrix A R N c) (history A R N c) R c) :
    Γ ⊢[PRAAx] pivot (matrix A R N (succ c)) r j ≐ qzero := by
  let E := matrix A R N c
  let H := history A R N c
  have same := matrix_succ (Γ := Γ) A R N c
  have old := unmarked_before A R N c r hu
  refine .orE (lt_or_eq_of_le (Order.le_of_lt_succ hj)) ?_ ?_
  · ipra_branch hlt with [hc, hr, h, same, old]
    refine (pivot_congr_matrix same r j).eqTrans
      ((GaussianRationalEliminationZeroColumn.next_preserves_column E R N H c c r j hr
        (le_trans hlt (le_trans (le_succ_self c) hc)) ?_).eqTrans (row_zero_at E H R c r j h hr old hlt))
    ipra_enter [hf] with [hlt, h]
    have sf := selected_correct E R H c c hf
    exact row_zero_at E H R c (selected E R H c c) j h sf.andE₁ sf.andE₂.andE₁ hlt
  · ipra_branch heq with [hA, hc, hr, hu, same, old]
    refine ((pivot_congr_matrix same r j).eqTrans (recode_congr (entry_congr (.eqRefl _) heq))).eqTrans
      (.orE (flag_cases E R H c c) ?_ ?_)
    · ipra_branch hf with [hr, old]
      exact (pivot_congr_matrix (next_failure E R N H c c hf) r c).eqTrans
        (failed_unmarked_zero E R H c c r hf hr old)
    · ipra_branch hf with [hA, hc, hr, hu]
      have selectedTag := history_pivot A R N c hf
      have notTag := unmarked_at (history A R N (succ c)) (succ c) r c hu (le_refl (succ c))
      exact (recode_congr (next_pivot_zero E R N H c c r (matrix_shape _ _ _ _ hA) hc hf hr
        (.impI (notTag.wk.impE (selectedTag.wk.eqTrans (congrSucc Prf.hyp0).eqSymm))))).eqTrans
        (recode_eq _ GaussianRationalSyntheticDivision.qzero_canonical)

private theorem advanced_row (A R N c r : PTm n) (hA : Γ ⊢[PRAAx] shape A R N)
    (hc : Γ ⊢[PRAAx] lt c N) (hr : Γ ⊢[PRAAx] lt r R)
    (hu : Γ ⊢[PRAAx] unmarked (history A R N (succ c)) (succ c) r)
    (h : Γ ⊢[PRAAx] zeroRows (matrix A R N c) (history A R N c) R c) : Γ ⊢[PRAAx] .all
    (lt (var 0) (succ (Syn.shift c)) ⟶
      pivot (matrix (Syn.shift A) (Syn.shift R) (Syn.shift N) (succ (Syn.shift c))) (Syn.shift r) (var 0) ≐ qzero) := by
  ipra_enter [hj] with [hA, hc, hr, hu, h]
  exact advanced_zero_at _ _ _ _ _ (var 0) hA hc hr hu hj h

theorem advanced_rows (A R N c : PTm n) (hA : Γ ⊢[PRAAx] shape A R N) (hc : Γ ⊢[PRAAx] lt c N)
    (h : Γ ⊢[PRAAx] zeroRows (matrix A R N c) (history A R N c) R c) :
    Γ ⊢[PRAAx] zeroRows (matrix A R N (succ c)) (history A R N (succ c)) R (succ c) := by
  unfold zeroRows
  ipra_enter [hr, hu] with [hA, hc, h]
  exact advanced_row _ _ _ _ (var 0) hA hc hr hu h

def prefixLaw (A R N c : PTm n) : Fm PTm n := le c N ⟶ zeroRows (matrix A R N c) (history A R N c) R c
def prefixSyntax (A R N c : PTm n) : BFm n := .imp (.le c N) (zeroRowsSyntax (matrix A R N c) (history A R N c) R c)
theorem prefix_formula (A R N c : PTm n) : formula (prefixSyntax A R N c) = prefixLaw A R N c := rfl
ipra_subst prefixLaw

theorem prefix_zero_rows (A R N c : PTm n) (hA : Γ ⊢[PRAAx] shape A R N) (hc : Γ ⊢[PRAAx] le c N) :
    Γ ⊢[PRAAx] zeroRows (matrix A R N c) (history A R N c) R c := by
  have all : Γ ⊢[PRAAx] .all (formula (prefixSyntax (Syn.shift A) (Syn.shift R) (Syn.shift N) (var 0))) := by
    refine Foundations.BoundedSyntaxInduction.induction _ ?_ ?_
    · simp only [prefix_formula,subst_prefixLaw,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      unfold prefixLaw zeroRows
      ipra_enter [_h0, _hr, _hu, hj]
      exact .botE _ (lt_zero_absurd _ hj)
    · simp only [prefix_formula,subst_prefixLaw,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      ipra_step [ih] with [hA] using [prefix_formula]
      unfold prefixLaw
      ipra_enter [hlt] with [hA, ih]
      exact advanced_rows _ _ _ (var 0) hA hlt (ih.impE (le_trans (le_succ_self _) hlt))
  ipra_elim all at c with [hc] using [prefix_formula, prefixLaw]

theorem actual_unmarked_row_zero_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (shape (var 0) (var 1) (var 2) ⟶ le (var 3) (var 2) ⟶ zeroRows (matrix (var 0) (var 1) (var 2) (var 3))
      (history (var 0) (var 1) (var 2) (var 3)) (var 1) (var 3)) :=
  closeUniv 4 (.impI (.impI (prefix_zero_rows _ _ _ _ Prf.hyp1 Prf.hyp0)))

end LeanProofs.IPRA.Analysis.GaussianRationalEliminationUnmarkedRows
