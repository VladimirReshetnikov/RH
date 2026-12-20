import IPRADerivations.Core.BinderTactics
import IPRADerivations.Foundations.BoundedInductTactic
import IPRADerivations.Analysis.RationalArithmetic.Spans.Pivoting.GaussianRationalPivotSearch

/-!
# Actual column-ordered rectangular elimination and tag history

The real recursor stores a pair of the current matrix and the actual
history. Column c uses the proved least unmarked/nonzero pivot scan;
its zero/succ(row) tag is appended to the stored list. Shape and the
bidirectional homogeneous-system transport are derived by genuine
bounded-syntax/QF induction. No stage, history, rank or null invariant
is a producer input. A rank-profile/free-variable theorem is separate.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Analysis.GaussianRationalEliminationLoop

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length empty empty_length append append_length entry_congr)
open LeanProofs.IPRA.Analysis.GaussianRationalMonicReduction (singleton singleton_length singleton_lookup)
open LeanProofs.IPRA.Analysis.GaussianRationalRowElimination (shape nullRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (A R N : PTm n) : PTm n := pairT A (pairT R N)
def advance (E H R N c : PTm n) : PTm n := pairT (GaussianRationalPivotSearch.next E R N H c c)
  (append H (singleton (GaussianRationalPivotSearch.tag E R H c c)))
def baseBody : PTm 1 := pairT (fstT (var 0)) empty
def stepBody : PTm 3 := advance (fstT (var 1)) (sndT (var 1))
  (fstT (sndT (var 2))) (sndT (sndT (var 2))) (var 0)
def stateF : PR 2 := rec2 baseBody stepBody
def state (A R N c : PTm n) : PTm n := ap2 stateF c (data A R N)
def matrix (A R N c : PTm n) : PTm n := fstT (state A R N c)
def history (A R N c : PTm n) : PTm n := sndT (state A R N c)

ipra_subst data
ipra_subst advance
ipra_subst state
ipra_subst matrix
ipra_subst history

theorem advance_congr {E E' H H' R R' N N' c c' : PTm n} (hE : Γ ⊢[PRAAx] E ≐ E')
    (hH : Γ ⊢[PRAAx] H ≐ H') (hR : Γ ⊢[PRAAx] R ≐ R') (hN : Γ ⊢[PRAAx] N ≐ N') (hc : Γ ⊢[PRAAx] c ≐ c') : Γ ⊢[PRAAx]
    advance E H R N c ≐ advance E' H' R' N' c' := by
  ipra_congr (advance (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5) with [hE, hH, hR, hN, hc]
theorem state_zero (A R N : PTm n) : Γ ⊢[PRAAx] state A R N zero ≐ pairT A empty := by
  have e := rec2_zero (Γ := Γ) baseBody stepBody (data A R N)
  simp only [baseBody,subst_pairT,subst_fstT,Foundations.SequenceComposition.subst_empty,Syn.subst_var,Syn.inst_zero] at e
  exact e.eqTrans (congrPairT (fst_pair _ _) (.eqRefl _))
theorem state_succ (A R N c : PTm n) : Γ ⊢[PRAAx] state A R N (succ c) ≐ advance (matrix A R N c) (history A R N c) R N c := by
  have e := rec2_succ (Γ := Γ) baseBody stepBody c (data A R N)
  simp only [stepBody,subst_advance,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] at e
  exact e.eqTrans (advance_congr (.eqRefl _) (.eqRefl _)
    (snd_pair _ _).fstE (snd_pair _ _).sndE (.eqRefl _))
theorem matrix_zero (A R N : PTm n) : Γ ⊢[PRAAx] matrix A R N zero ≐ A := (state_zero _ _ _).fstE
theorem history_zero (A R N : PTm n) : Γ ⊢[PRAAx] history A R N zero ≐ empty := (state_zero _ _ _).sndE
theorem matrix_succ (A R N c : PTm n) : Γ ⊢[PRAAx] matrix A R N (succ c) ≐
    GaussianRationalPivotSearch.next (matrix A R N c) R N (history A R N c) c c :=
  (state_succ _ _ _ _).fstE
theorem history_succ (A R N c : PTm n) : Γ ⊢[PRAAx] history A R N (succ c) ≐
    append (history A R N c) (singleton (GaussianRationalPivotSearch.tag (matrix A R N c) R (history A R N c) c c)) :=
  (state_succ _ _ _ _).sndE

theorem history_length (A R N c : PTm n) : Γ ⊢[PRAAx] length (history A R N c) ≐ c := by
  have all : Γ ⊢[PRAAx] .all (length (history (Syn.shift A) (Syn.shift R) (Syn.shift N) (var 0)) ≐ var 0) := by
    ipra_qfind [subst_length, subst_history]
    · exact (congrFst (history_zero _ _ _)).eqTrans empty_length
    · exact (congrFst (history_succ _ _ _ _)).eqTrans ((append_length _ _).eqTrans
        ((congrAdd Prf.hyp0 (singleton_length _)).eqTrans (succ_eq_add_one _).eqSymm))
  simpa only [Fm.subst_eq,subst_length,subst_history,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using all.allE c

ipra_bounded shape (A R N) as shapeSyntax shape_formula
@[simp] theorem subst_shapeSyntax {k : ℕ} (σ : Fin n → PTm k) (A R N : PTm n) :
    (shapeSyntax A R N).subst σ = shapeSyntax (Syn.subst σ A) (Syn.subst σ R) (Syn.subst σ N) := by
  simp [shapeSyntax,Foundations.BoundedSyntax.BFm.subst,Foundations.BoundedFormulas.subst_up_shift']

theorem matrix_shape (A R N c : PTm n) (hA : Γ ⊢[PRAAx] shape A R N) : Γ ⊢[PRAAx] shape (matrix A R N c) R N := by
  ipra_binduct c using [shape_formula, GaussianRationalRowElimination.subst_shape, subst_matrix]
  · exact GaussianRationalPivotSearch.shape_congr (matrix_zero _ _ _).eqSymm hA
  · exact GaussianRationalPivotSearch.shape_congr (matrix_succ _ _ _ _).eqSymm
      (GaussianRationalPivotSearch.next_shape _ _ _ _ _ _ Prf.hyp0)

theorem history_previous (A R N c j : PTm n) (hj : Γ ⊢[PRAAx] lt j c) : Γ ⊢[PRAAx]
    entry (history A R N (succ c)) j ≐ entry (history A R N c) j :=
  (entry_congr (history_succ _ _ _ _) (.eqRefl _)).eqTrans
    (Foundations.SequenceComposition.append_left (lt_congr (.eqRefl _) (history_length _ _ _ _).eqSymm hj))
theorem append_last (H a : PTm n) : Γ ⊢[PRAAx] entry (append H (singleton a)) (length H) ≐ a :=
  (entry_congr (.eqRefl _) (add_zero (length H)).eqSymm).eqTrans
    ((Foundations.SequenceComposition.append_right (a := H) (b := singleton a) (i := zero)
      (Order.zero_lt_of_eq_succ (singleton_length a))).eqTrans (singleton_lookup _))
theorem history_tag (A R N c : PTm n) : Γ ⊢[PRAAx] entry (history A R N (succ c)) c ≐
    GaussianRationalPivotSearch.tag (matrix A R N c) R (history A R N c) c c :=
  (entry_congr (history_succ _ _ _ _) (history_length _ _ _ _).eqSymm).eqTrans (append_last _ _)
theorem history_skip (A R N c : PTm n)
    (hf : Γ ⊢[PRAAx] GaussianRationalPivotSearch.flag (matrix A R N c) R (history A R N c) c c ≐ zero) : Γ ⊢[PRAAx]
    entry (history A R N (succ c)) c ≐ zero := (history_tag _ _ _ _).eqTrans (GaussianRationalPivotSearch.tag_failure _ _ _ _ _ hf)
theorem history_pivot (A R N c : PTm n)
    (hf : Γ ⊢[PRAAx] GaussianRationalPivotSearch.flag (matrix A R N c) R (history A R N c) c c ≐ one) : Γ ⊢[PRAAx]
    entry (history A R N (succ c)) c ≐ succ (GaussianRationalPivotSearch.selected (matrix A R N c) R (history A R N c) c c) :=
  (history_tag _ _ _ _).eqTrans (GaussianRationalPivotSearch.tag_success _ _ _ _ _ hf)

ipra_bounded nullRows (E R N l) as nullSyntax null_formula
def nullLaw (A R N l c : PTm n) : Fm PTm n := le c N ⟶
  Fm.iff (nullRows A R N l) (nullRows (matrix A R N c) R N l)
ipra_bounded nullLaw (A R N l c) as nullLawSyntax null_law_formula using [null_formula]
ipra_subst nullLaw [Fm.iff]

theorem prefix_null_equivalence (A R N l c : PTm n) (hA : Γ ⊢[PRAAx] shape A R N) (hc : Γ ⊢[PRAAx] le c N) : Γ ⊢[PRAAx]
    Fm.iff (nullRows A R N l) (nullRows (matrix A R N c) R N l) := by
  have rule : Γ ⊢[PRAAx] nullLaw A R N l c := by
    ipra_binduct c using [null_law_formula, subst_nullLaw]
    · refine .impI ?_
      ipra_rw [matrix_zero A R N] using [Fm.iff]
      exact Prf.iffRefl _
    · refine .impI ?_
      ipra_step [ih, bound] with [hA]
      have prior := Prf.impE ih (le_trans (le_succ_self _) bound)
      ipra_rw [matrix_succ _ _ _ _] using [Fm.iff]
      exact prior.iffTrans (GaussianRationalPivotSearch.next_null_equivalence
        _ _ _ _ _ _ _ (matrix_shape _ _ _ _ hA) bound)
  exact .impE rule hc

theorem final_null_equivalence (A R N l : PTm n) (hA : Γ ⊢[PRAAx] shape A R N) : Γ ⊢[PRAAx]
    Fm.iff (nullRows A R N l) (nullRows (matrix A R N N) R N l) := prefix_null_equivalence _ _ _ _ _ hA (le_refl _)

/-! The actual PR4 retains the queried numerical prefix as a returned field. -/
def output (A R N c : PTm n) : PTm n := pairT (matrix A R N c) (pairT (history A R N c) c)
def outputF : PR 4 := PTm.toPR (output (var 0) (var 1) (var 2) (var 3))
def run (A R N c : PTm n) : PTm n := app outputF ![A,R,N,c]
def fields (p : PTm n) : Fin 3 → PTm n := ![fstT p,fstT (sndT p),sndT (sndT p)]
ipra_subst output
ipra_subst run
@[simp] theorem subst_fields {k : ℕ} (σ : Fin n → PTm k) (p : PTm n) (i : Fin 3) :
    Syn.subst σ (fields p i) = fields (Syn.subst σ p) i :=
  subst_pairVectorField σ 2 p i
theorem program_at (A R N c : PTm n) : Γ ⊢[PRAAx] run A R N c ≐ output A R N c := by
  simpa [run,outputF] using toPR_eq (Γ := Γ) (output (var 0) (var 1) (var 2) (var 3) : PTm 4) ![A,R,N,c]
theorem returned_fields (A R N c : PTm n) (i : Fin 3) : Γ ⊢[PRAAx]
    fields (run A R N c) i ≐ ![matrix A R N c,history A R N c,c] i :=
  pairVectorField_eq 2 _ (program_at A R N c) i
theorem returned_history_length (A R N c : PTm n) : Γ ⊢[PRAAx]
    length (fields (run A R N c) 1) ≐ fields (run A R N c) 2 :=
  (congrFst (returned_fields _ _ _ _ 1)).eqTrans ((history_length _ _ _ _).eqTrans (returned_fields _ _ _ _ 2).eqSymm)
theorem returned_shape (A R N c : PTm n) (hA : Γ ⊢[PRAAx] shape A R N) : Γ ⊢[PRAAx]
    shape (fields (run A R N c) 0) R N := GaussianRationalPivotSearch.shape_congr
      (returned_fields _ _ _ _ 0).eqSymm (matrix_shape _ _ _ _ hA)
theorem returned_null_equivalence (A R N c l : PTm n) (hA : Γ ⊢[PRAAx] shape A R N) (hc : Γ ⊢[PRAAx] le c N) : Γ ⊢[PRAAx]
    Fm.iff (nullRows A R N l) (nullRows (fields (run A R N c) 0) R N l) := by
  have actual := prefix_null_equivalence A R N l c hA hc
  exact .andI (.impI (GaussianRationalRowElimination.null_rows_congr (returned_fields _ _ _ _ 0).wk.eqSymm (actual.wk.iffMp Prf.hyp0)))
    (.impI (actual.wk.iffMpr (GaussianRationalRowElimination.null_rows_congr (returned_fields _ _ _ _ 0).wk Prf.hyp0)))

theorem actual_base_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
    (state (var 0) (var 1) (var 2) zero ≐ pairT (var 0) empty) := closeUniv 3 (state_zero _ _ _)
theorem actual_successor_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (state (var 0) (var 1) (var 2) (succ (var 3)) ≐
      advance (matrix (var 0) (var 1) (var 2) (var 3)) (history (var 0) (var 1) (var 2) (var 3)) (var 1) (var 2) (var 3)) :=
  closeUniv 4 (state_succ _ _ _ _)
theorem actual_history_length_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (length (history (var 0) (var 1) (var 2) (var 3)) ≐ var 3) := closeUniv 4 (history_length _ _ _ _)
theorem actual_history_previous_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (lt (var 4) (var 3) ⟶ entry (history (var 0) (var 1) (var 2) (succ (var 3))) (var 4) ≐
      entry (history (var 0) (var 1) (var 2) (var 3)) (var 4)) :=
  closeUniv 5 (.impI (history_previous _ _ _ _ _ Prf.hyp0))
theorem actual_history_tag_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (entry (history (var 0) (var 1) (var 2) (succ (var 3))) (var 3) ≐
      GaussianRationalPivotSearch.tag (matrix (var 0) (var 1) (var 2) (var 3)) (var 1)
        (history (var 0) (var 1) (var 2) (var 3)) (var 3) (var 3)) := closeUniv 4 (history_tag _ _ _ _)
theorem actual_history_skip_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (GaussianRationalPivotSearch.flag (matrix (var 0) (var 1) (var 2) (var 3)) (var 1)
      (history (var 0) (var 1) (var 2) (var 3)) (var 3) (var 3) ≐ zero ⟶
        entry (history (var 0) (var 1) (var 2) (succ (var 3))) (var 3) ≐ zero) := closeUniv 4 (.impI (history_skip _ _ _ _ Prf.hyp0))
theorem actual_history_pivot_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (GaussianRationalPivotSearch.flag (matrix (var 0) (var 1) (var 2) (var 3)) (var 1)
      (history (var 0) (var 1) (var 2) (var 3)) (var 3) (var 3) ≐ one ⟶
        entry (history (var 0) (var 1) (var 2) (succ (var 3))) (var 3) ≐
          succ (GaussianRationalPivotSearch.selected (matrix (var 0) (var 1) (var 2) (var 3)) (var 1)
            (history (var 0) (var 1) (var 2) (var 3)) (var 3) (var 3))) := closeUniv 4 (.impI (history_pivot _ _ _ _ Prf.hyp0))
theorem actual_rectangular_shape_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (shape (var 0) (var 1) (var 2) ⟶ shape (matrix (var 0) (var 1) (var 2) (var 3)) (var 1) (var 2)) :=
  closeUniv 4 (.impI (matrix_shape _ _ _ _ Prf.hyp0))
theorem actual_prefix_null_transport_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (shape (var 0) (var 1) (var 2) ⟶ le (var 3) (var 2) ⟶
      Fm.iff (nullRows (var 0) (var 1) (var 2) (var 4))
        (nullRows (matrix (var 0) (var 1) (var 2) (var 3)) (var 1) (var 2) (var 4))) :=
  closeUniv 5 (.impI (.impI (prefix_null_equivalence _ _ _ _ _ Prf.hyp1 Prf.hyp0)))
theorem actual_final_null_transport_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (shape (var 0) (var 1) (var 2) ⟶ Fm.iff (nullRows (var 0) (var 1) (var 2) (var 3))
      (nullRows (matrix (var 0) (var 1) (var 2) (var 2)) (var 1) (var 2) (var 3))) :=
  closeUniv 4 (.impI (final_null_equivalence _ _ _ _ Prf.hyp0))
theorem actual_program_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (run (var 0) (var 1) (var 2) (var 3) ≐ output (var 0) (var 1) (var 2) (var 3)) := closeUniv 4 (program_at _ _ _ _)
theorem actual_returned_history_length_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (length (fields (run (var 0) (var 1) (var 2) (var 3)) 1) ≐ fields (run (var 0) (var 1) (var 2) (var 3)) 2) :=
  closeUniv 4 (returned_history_length _ _ _ _)
theorem actual_returned_null_transport_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (shape (var 0) (var 1) (var 2) ⟶ le (var 3) (var 2) ⟶ Fm.iff (nullRows (var 0) (var 1) (var 2) (var 4))
      (nullRows (fields (run (var 0) (var 1) (var 2) (var 3)) 0) (var 1) (var 2) (var 4))) :=
  closeUniv 5 (.impI (.impI (returned_null_equivalence _ _ _ _ _ Prf.hyp1 Prf.hyp0)))

end LeanProofs.IPRA.Analysis.GaussianRationalEliminationLoop
