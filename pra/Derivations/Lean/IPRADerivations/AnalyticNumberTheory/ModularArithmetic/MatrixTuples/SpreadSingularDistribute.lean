import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularAddition

/-! Multiplication distributes on both sides of tuple addition.
The column action is already additive in the vector. For a
sum of matrices, split each row using the same paired sum. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra exports
open SpreadKrylov hiding digit
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.BoundedReflection (allB exB wit all_elim all_intro all_cases ex_elim ex_intro ex_least ex_cases one_ne_zero)
open LeanProofs.IPRA.PairedSum (mix_at sum_mix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem added_row (p N s a b l u i : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hl : Γ ⊢[PRAAx] lt l s) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] rem (rowValue p N (addTuples p N s a b) l u i) p ≐
      rem (rowValue p N a l u i + rowValue p N b l u i) p := by
  unfold rowValue
  refine Prf.eqTrans ?_ (congrAp2 remF (sum_mix factorBody factorBody N
    (pairT i (rowData p N a l u)) (pairT i (rowData p N b l u))) (.eqRefl _))
  refine rem_sum_congr _ _ _ _ _ (Common.pos_of_two_le hp) ?_
  ipra_enter [hj] with [hp,hl,hi] using [subst_rowData,subst_addTuples]
  ipra_rw [mix_at,factor_at,factor_at,factor_at] using [subst_rowData,subst_cell,subst_digit]
  have pos := Common.pos_of_two_le hp
  ipra_scope j sh Δ shifting [a,b]
  have e := add_cell _ _ _ a' b' _ _ _ hp hl hi hj
  refine (rem_mul_congr pos (rem_eq_of_eq_rem pos e) (.eqRefl _)).eqTrans ?_
  exact congrAp2 remF (add_mul _ _ _) (.eqRefl _)

theorem read_added (p N a b l u v i : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] digit p (plusWord p N (act p N a l u) (act p N b l v)) i ≐
      rem (rowValue p N a l u i + rowValue p N b l v i) p := by
  have pos := Common.pos_of_two_le hp
  refine (padd_coef _ _ _ _ (le_trans Common.one_le_two hp) hi).eqTrans ?_
  exact rem_add_congr pos (rem_eq_of_eq_rem pos (act_digit _ _ _ _ _ _ hp hi))
    (rem_eq_of_eq_rem pos (act_digit _ _ _ _ _ _ hp hi))

theorem act_sum (p N a l u v : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] act p N a l (plusWord p N u v) ≐
      plusWord p N (act p N a l u) (act p N a l v) := by
  have pos := le_trans Common.one_le_two hp
  have e : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      digit (Syn.shift p) (Syn.shift (act p N a l (plusWord p N u v))) (var 0) ≐
      digit (Syn.shift p) (Syn.shift (plusWord p N (act p N a l u) (act p N a l v))) (var 0)) := by
    ipra_enter [hi] with [hp] using [subst_digit,subst_act,subst_plusWord]
    exact (act_digit _ _ _ _ _ _ hp hi).eqTrans
      ((add_row _ _ _ _ _ _ _ hp).eqTrans (read_added _ _ _ _ _ _ _ _ hp hi).eqSymm)
  exact word_ext pos (act_lt _ _ _ _ _ hp) (padd_lt _ _ _ _ pos) (e.allOpen.wk.impE .hyp0)

theorem sum_act (p N s a b l u : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hl : Γ ⊢[PRAAx] lt l s) :
    Γ ⊢[PRAAx] act p N (addTuples p N s a b) l u ≐
      plusWord p N (act p N a l u) (act p N b l u) := by
  have pos := le_trans Common.one_le_two hp
  have e : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      digit (Syn.shift p) (Syn.shift (act p N (addTuples p N s a b) l u)) (var 0) ≐
      digit (Syn.shift p) (Syn.shift (plusWord p N (act p N a l u) (act p N b l u))) (var 0)) := by
    ipra_enter [hi] with [hp,hl] using [subst_digit,subst_act,subst_plusWord,subst_addTuples]
    exact (act_digit _ _ _ _ _ _ hp hi).eqTrans
      ((added_row _ _ _ _ _ _ _ _ hp hl hi).eqTrans (read_added _ _ _ _ _ _ _ _ hp hi).eqSymm)
  exact word_ext pos (act_lt _ _ _ _ _ hp) (padd_lt _ _ _ _ pos) (e.allOpen.wk.impE .hyp0)

#print axioms added_row
#print axioms act_sum
#print axioms sum_act

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
