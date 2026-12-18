import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularDot

/-! Matrix products act by composition. The adjoint identity
exchanges the two sums before their residues are read back
as coordinates of the resulting vector. -/

set_option autoImplicit false
set_option maxHeartbeats 610000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra exports
open SpreadKrylov hiding digit
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.BoundedReflection (allB exB wit all_elim all_intro all_cases ex_elim ex_intro ex_least ex_cases one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem product_step (p N s a b l i : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hl : Γ ⊢[PRAAx] lt l s) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] leftStep entries (rowB entries) p N (args p N b l)
      (pairT i (args p N a l)) (pairT i (args p N (product p N s a b) l)) := by
  unfold leftStep
  ipra_enter [hj] with [hp,hl,hi] using [subst_args,subst_product,subst_dot]
  ipra_rw [row_at,entries_at,column_dot _ _ _ _ _ _ _ hp]
    using [subst_inst3,subst_cell,subst_rowValue,subst_column]
  exact rem_eq_of_eq_rem (Common.pos_of_two_le hp) (product_cell _ _ _ _ _ _ _ _ hp hl hi hj)

theorem action_step (p N b l v : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] rightStep entries vectorDigit p N (args p N b l)
      (pairT p v) (pairT p (act p N b l v)) := by
  unfold rightStep
  ipra_enter [hi] with [hp] using [subst_args,subst_act,subst_dot]
  ipra_rw [coordinates_at,row_dot] using [subst_digit,subst_rowValue]
  exact rem_eq_of_eq_rem (Common.pos_of_two_le hp) (act_digit _ _ _ _ _ _ hp hi)

theorem composition_digit (p N s a b l v i : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hl : Γ ⊢[PRAAx] lt l s) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] digit p (act p N (product p N s a b) l v) i ≐
      digit p (act p N a l (act p N b l v)) i := by
  have e := adjoint _ _ _ _ _ _ _ _ _ _ hp
    (product_step p N s a b l i hp hl hi) (action_step p N b l v hp)
  ipra_rw [row_dot,row_dot] at e using [subst_rowValue,subst_dot]
  exact (act_digit _ _ _ _ _ _ hp hi).eqTrans (e.eqTrans (act_digit _ _ _ _ _ _ hp hi).eqSymm)

theorem composition (p N s a b l v : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hl : Γ ⊢[PRAAx] lt l s) :
    Γ ⊢[PRAAx] act p N (product p N s a b) l v ≐ act p N a l (act p N b l v) := by
  have h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      digit (Syn.shift p) (Syn.shift (act p N (product p N s a b) l v)) (var 0) ≐
      digit (Syn.shift p) (Syn.shift (act p N a l (act p N b l v))) (var 0)) := by
    ipra_enter [hi] with [hp,hl] using [subst_digit,subst_act,subst_product]
    exact composition_digit _ _ _ _ _ _ _ _ hp hl hi
  exact word_ext (le_trans Common.one_le_two hp) (act_lt _ _ _ _ _ hp)
    (act_lt _ _ _ _ _ hp) (h.allOpen.wk.impE .hyp0)

#print axioms product_step
#print axioms action_step
#print axioms composition

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
