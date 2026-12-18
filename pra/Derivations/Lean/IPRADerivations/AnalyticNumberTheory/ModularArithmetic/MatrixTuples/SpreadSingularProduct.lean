import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularColumn

/-! Pack a product of two matrix tuples. At each place the j-th
column is the image of the j-th column of the right operand
under the action of the left operand. -/

set_option autoImplicit false
set_option maxHeartbeats 610000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra exports
open SpreadKrylov hiding digit
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.BoundedReflection (allB exB wit all_elim all_intro all_cases ex_elim ex_intro ex_least ex_cases one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def entryBody : PTm 3 :=
  let t := fstT (var 2)
  let p := fstT (fstT t)
  let N := sndT (fstT t)
  let l := sndT (var 2)
  rowValue p N (fstT (sndT t)) l (column p N (sndT (sndT t)) l (var 1)) (var 0)

def productBody : PTm 2 :=
  let p := fstT (fstT (var 1))
  let N := sndT (fstT (var 1))
  rectangle entryBody p N N (pairT (var 1) (var 0))

def product (p N s a b : PTm n) := word productBody (base p N) s (args p N a b)

ipra_subst product

theorem entry_at (p N a b l i j : PTm n) :
    Γ ⊢[PRAAx] inst3 entryBody i j (pairT (args p N a b) l) ≐
      rowValue p N a l (column p N b l j) i := by
  unfold args
  ipra_eval [entryBody,subst_rowValue,subst_column]

theorem product_at (p N a b l : PTm n) :
    Γ ⊢[PRAAx] inst2 productBody l (args p N a b) ≐
      rectangle entryBody p N N (pairT (args p N a b) l) := by
  unfold args
  ipra_eval [productBody,subst_rectangle]

theorem product_lt (p N s a b : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] lt (product p N s a b) (volume p N s) := below _ _ _ _ (two_le_base _ _ hp hn)

theorem product_matrix (p N s a b l : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] le one N) (hl : Γ ⊢[PRAAx] lt l s) :
    Γ ⊢[PRAAx] digit (base p N) (product p N s a b) l ≐
      rectangle entryBody p N N (pairT (args p N a b) l) := by
  have h := two_le_base _ _ hp hn
  refine (read_word _ _ _ _ _ h hl).eqTrans
    ((congrAp2 remF (product_at _ _ _ _ _) (.eqRefl _)).eqTrans ?_)
  exact (Division.div_mod_of_lt (Common.pos_of_two_le h) (below _ _ _ _ hp)).andE₂

theorem product_cell (p N s a b l i j : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hl : Γ ⊢[PRAAx] lt l s) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell p N (product p N s a b) l i j ≐
      rem (rowValue p N a l (column p N b l j) i) p := by
  have hn := le_trans (Common.one_le_succ _) hi
  unfold cell
  ipra_rw [product_matrix _ _ _ _ _ _ hp hn hl,mul_comm N i] using [subst_digit,subst_rectangle]
  refine (read_word _ _ _ _ _ hp (Order.mul_add_lt_mul hi hj)).eqTrans ?_
  exact congrAp2 remF ((flat_at _ _ _ _ _ hj).eqTrans (entry_at _ _ _ _ _ _ _)) (.eqRefl _)

theorem product_column (p N s a b l j : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hl : Γ ⊢[PRAAx] lt l s) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] column p N (product p N s a b) l j ≐ act p N a l (column p N b l j) := by
  have h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      digit (Syn.shift p) (Syn.shift (column p N (product p N s a b) l j)) (var 0) ≐
      digit (Syn.shift p) (Syn.shift (act p N a l (column p N b l j))) (var 0)) := by
    ipra_enter [hi] with [hp,hl,hj] using [subst_digit,subst_product,subst_column,subst_act]
    exact (column_digit _ _ _ _ _ _ hp hi).eqTrans
      ((product_cell _ _ _ _ _ _ _ _ hp hl hi hj).eqTrans (act_digit _ _ _ _ _ _ hp hi).eqSymm)
  exact word_ext (le_trans Common.one_le_two hp) (column_lt _ _ _ _ _ hp)
    (act_lt _ _ _ _ _ hp) (h.allOpen.wk.impE .hyp0)

#print axioms product_lt
#print axioms product_cell
#print axioms product_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
