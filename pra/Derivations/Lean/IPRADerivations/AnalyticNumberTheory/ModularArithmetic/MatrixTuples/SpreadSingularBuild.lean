import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularBasis
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularClosure

/-! Build a tuple from a program for its columns. The only
bound required to recover a column is the length of that
particular vector. -/

set_option autoImplicit false
set_option maxHeartbeats 410000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra exports
open SpreadKrylov hiding digit
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.BoundedReflection (allB exB wit all_elim all_intro all_cases ex_elim ex_intro ex_least ex_cases one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def buildCell (f : PTm 2) : PTm 3 :=
  digit (fstT (fstT (var 2))) (inst2 f (var 1) (var 2)) (var 0)

def buildPlace (f : PTm 2) : PTm 2 :=
  let p := fstT (fstT (var 1))
  let N := sndT (fstT (var 1))
  rectangle (buildCell f) p N N (args p N (sndT (var 1)) (var 0))

def build (f : PTm 2) (p N s a : PTm n) :=
  word (buildPlace f) (base p N) s (pairT (pairT p N) a)

ipra_subst build

theorem buildCell_at (f : PTm 2) (p N a l i j : PTm n) :
    Γ ⊢[PRAAx] inst3 (buildCell f) i j (args p N a l) ≐
      digit p (inst2 f j (args p N a l)) i := by
  unfold args
  ipra_eval [buildCell,subst_inst2,subst_digit]

theorem buildPlace_at (f : PTm 2) (p N a l : PTm n) :
    Γ ⊢[PRAAx] inst2 (buildPlace f) l (pairT (pairT p N) a) ≐
      rectangle (buildCell f) p N N (args p N a l) := by
  ipra_eval [buildPlace,subst_rectangle,subst_args]

theorem build_lt (f : PTm 2) (p N s a : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] lt (build f p N s a) (volume p N s) := below _ _ _ _ (two_le_base _ _ hp hn)

theorem build_matrix (f : PTm 2) (p N s a l : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] le one N) (hl : Γ ⊢[PRAAx] lt l s) :
    Γ ⊢[PRAAx] digit (base p N) (build f p N s a) l ≐
      rectangle (buildCell f) p N N (args p N a l) := by
  have h := two_le_base _ _ hp hn
  refine (read_word _ _ _ _ _ h hl).eqTrans
    ((congrAp2 remF (buildPlace_at _ _ _ _ _) (.eqRefl _)).eqTrans ?_)
  exact (Division.div_mod_of_lt (Common.pos_of_two_le h) (below _ _ _ _ hp)).andE₂

theorem build_cell (f : PTm 2) (p N s a l i j : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hl : Γ ⊢[PRAAx] lt l s) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell p N (build f p N s a) l i j ≐ digit p (inst2 f j (args p N a l)) i := by
  have hn := le_trans (Common.one_le_succ _) hi
  unfold cell
  ipra_rw [build_matrix _ _ _ _ _ _ hp hn hl,mul_comm N i] using [subst_digit,subst_rectangle]
  refine (read_word _ _ _ _ _ hp (Order.mul_add_lt_mul hi hj)).eqTrans
    ((congrAp2 remF ((flat_at _ _ _ _ _ hj).eqTrans (buildCell_at _ _ _ _ _ _ _)) (.eqRefl _)).eqTrans ?_)
  exact (Division.div_mod_of_lt (Common.pos_of_two_le hp) (Euler.rem_lt hp _)).andE₂

theorem build_column (f : PTm 2) (p N s a l j : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hl : Γ ⊢[PRAAx] lt l s) (hj : Γ ⊢[PRAAx] lt j N)
    (h : Γ ⊢[PRAAx] lt (inst2 f j (args p N a l)) (pw p N)) :
    Γ ⊢[PRAAx] column p N (build f p N s a) l j ≐ inst2 f j (args p N a l) := by
  have e : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      digit (Syn.shift p) (Syn.shift (column p N (build f p N s a) l j)) (var 0) ≐
      digit (Syn.shift p) (Syn.shift (inst2 f j (args p N a l))) (var 0)) := by
    ipra_enter [hi] with [hp,hl,hj] using [subst_digit,subst_column,subst_build,subst_args]
    exact (column_digit _ _ _ _ _ _ hp hi).eqTrans (build_cell _ _ _ _ _ _ _ _ hp hl hi hj)
  exact word_ext (le_trans Common.one_le_two hp) (column_lt _ _ _ _ _ hp) h
    (e.allOpen.wk.impE .hyp0)

#print axioms build_lt
#print axioms build_cell
#print axioms build_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
