import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexOrbitStep

/-! A first-column equation between two tables satisfying the same
companion recursion determines all the coordinates in the given
power basis. No division by the determinant occurs in the induction. -/

set_option autoImplicit false
set_option maxHeartbeats 290000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open GaussianPolynomialDeterminantTerms (cell)
open TerminalIndexedColumn (first compose_at)
open TerminalIndexedCompanion (companion subst_companion)
open TerminalIndexedLattice (walk start subst_walk)
open TerminalIndexedMatrix (same sameRow mul lift subst_mul subst_lift)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def law (C B D U m j : PTm n) := lt j m ⟶ state C B D U m j

private def check (C B D U m j : PTm n) : BFm n :=
  let T := mul (lift B m) (lift (walk (companion C m) U m j) m) m
  .imp (.le (succ j) m) (.all m (.eq (cell (Syn.shift (lift D m)) (var 0) (Syn.shift j))
    (cell (Syn.shift T) (var 0) (Syn.shift (zero : PTm n)))))

private theorem check_eq (C B D U m j : PTm n) :
    formula (check C B D U m j) = law C B D U m j := rfl

ipra_subst law [subst_state]

theorem at_power (G C B D U m j : PTm n)
    (b : Γ ⊢[PRAAx] shifts G C B m) (d : Γ ⊢[PRAAx] shifts G C D m)
    (e : Γ ⊢[PRAAx] first (lift D m) (mul (lift B m) (lift U m) m) m)
    (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] state C B D U m j := by
  let S := check (Syn.shift C) (Syn.shift B) (Syn.shift D) (Syn.shift U) (Syn.shift m) (var 0)
  have all : Γ ⊢[PRAAx] .all (formula S) := by
    apply Foundations.BoundedSyntaxInduction.induction S
    · simp only [S,check_eq,subst_law,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      unfold law state
      ipra_rw [start (companion C m) U m] using [TerminalIndexedColumn.subst_equal,subst_mul,subst_lift]
      exact .impI e.wk
    · simp only [S,check_eq,subst_law,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      ipra_step [ih] with [b,d] using [subst_shifts]
      unfold law at ih ⊢
      ipra_enter [hn] with [b,d,ih]
      have h := le_trans (le_succ_self (succ (var 0))) hn
      exact step _ _ _ _ _ _ _ b d h hn (ih.impE h)
  simp only [S,check_eq] at all
  ipra_elim all at j with [hj] using [law,subst_state]

theorem coordinates (G C B D U m : PTm n)
    (b : Γ ⊢[PRAAx] shifts G C B m) (d : Γ ⊢[PRAAx] shifts G C D m)
    (e : Γ ⊢[PRAAx] first (lift D m) (mul (lift B m) (lift U m) m) m) :
    Γ ⊢[PRAAx] same (lift D m) (mul (lift B m) (lift (collect (companion C m) U m) m) m) m := by
  unfold same sameRow
  ipra_enter [hi,hj] with [b,d,e] using [subst_shifts,subst_mul,subst_lift,subst_collect,
    subst_companion,TerminalIndexedColumn.subst_first]
  have hm := le_trans (Common.one_le_succ _) hi
  exact (TerminalIndexedColumn.get (at_power _ _ _ _ _ _ _ b d e hj) hi).eqTrans
    (compose_at _ (column _ _ _ _ hj) hi hj hm).eqSymm

#print axioms at_power
#print axioms coordinates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexOrbit
