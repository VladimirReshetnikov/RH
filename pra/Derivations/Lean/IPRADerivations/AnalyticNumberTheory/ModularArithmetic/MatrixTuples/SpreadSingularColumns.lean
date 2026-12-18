import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularComposition
import IPRADerivations.Core.SpecializeTactic

/-! A tuple is determined by its bounded family of vector
columns. No invertibility assumption is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra exports
open SpreadKrylov hiding digit
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.BoundedReflection (allB exB wit all_elim all_intro all_cases ex_elim ex_intro ex_least ex_cases one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def columnsAgree (p N a b l : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    column (Syn.shift p) (Syn.shift N) (Syn.shift a) (Syn.shift l) (var 0) ≐
    column (Syn.shift p) (Syn.shift N) (Syn.shift b) (Syn.shift l) (var 0))

ipra_subst columnsAgree [Syn.subst_shift,Syn.shift_subst]

theorem recover_entry (p N a b l i j : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (h : Γ ⊢[PRAAx] columnsAgree p N a b l) :
    Γ ⊢[PRAAx] cell p N a l i j ≐ cell p N b l i j := by
  ipra_specialize h at j as e with [hj] using [columnsAgree,subst_column]
  ipra_rw [← column_digit p N a l i j hp hi,← column_digit p N b l i j hp hi,e]
    using [subst_digit,subst_column]

theorem matrix_of_columns (p N a b l : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] le one N) (h : Γ ⊢[PRAAx] columnsAgree p N a b l) :
    Γ ⊢[PRAAx] digit (base p N) a l ≐ digit (base p N) b l := by
  have hb := two_le_base _ _ hp hn
  have e : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (N*N)) ⟶
      digit (Syn.shift p) (Syn.shift (digit (base p N) a l)) (var 0) ≐
      digit (Syn.shift p) (Syn.shift (digit (base p N) b l)) (var 0)) := by
    ipra_enter [hd] with [hp,hn,h] using [subst_columnsAgree,subst_digit,subst_base]
    have pos := Common.pos_of_one_le hn
    have dis := div_mod_at (x := var 0) pos
    have d := recover_entry _ _ _ _ _ _ _ hp (Division.quo_lt_of_lt_mul pos hd) dis.andE₂ h
    unfold cell at d
    ipra_rw [← dis.andE₁] at d using [subst_digit]
    exact d
  exact word_ext (le_trans Common.one_le_two hp) (Euler.rem_lt hb _) (Euler.rem_lt hb _)
    (e.allOpen.wk.impE .hyp0)

theorem columns_ext (p N s a b : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] le one N) (ha : Γ ⊢[PRAAx] lt a (volume p N s))
    (hb : Γ ⊢[PRAAx] lt b (volume p N s))
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift s) ⟶
      columnsAgree (Syn.shift p) (Syn.shift N) (Syn.shift a) (Syn.shift b) (var 0))) :
    Γ ⊢[PRAAx] a ≐ b := by
  have e : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift s) ⟶
      digit (Syn.shift (base p N)) (Syn.shift a) (var 0) ≐
      digit (Syn.shift (base p N)) (Syn.shift b) (var 0)) := by
    ipra_enter [hl] with [hp,hn] using [subst_digit,subst_base]
    exact matrix_of_columns _ _ _ _ _ hp hn (h.allOpen.wk.impE hl)
  exact word_ext (le_trans Common.one_le_two (two_le_base _ _ hp hn)) ha hb (e.allOpen.wk.impE .hyp0)

#print axioms matrix_of_columns
#print axioms columns_ext

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
