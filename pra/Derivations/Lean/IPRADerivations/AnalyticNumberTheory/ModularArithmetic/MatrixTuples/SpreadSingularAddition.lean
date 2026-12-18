import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularLaws

/-! Add matrix tuples by adding their columns over the residue
ring. The two operands may be arbitrary ambient words. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra exports
open SpreadKrylov hiding digit
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.BoundedReflection (allB exB wit all_elim all_intro all_cases ex_elim ex_intro ex_least ex_cases one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def columnSum : PTm 2 :=
  let t := var 1
  let p := fstT (fstT t)
  let N := sndT (fstT t)
  let a := fstT (sndT t)
  let l := sndT (sndT t)
  plusWord p N (column p N (fstT a) l (var 0)) (column p N (sndT a) l (var 0))

def addTuples (p N s a b : PTm n) := build columnSum p N s (pairT a b)

ipra_subst addTuples

theorem columnSum_at (p N a b l j : PTm n) :
    Γ ⊢[PRAAx] inst2 columnSum j (args p N (pairT a b) l) ≐
      plusWord p N (column p N a l j) (column p N b l j) := by
  unfold args
  ipra_eval [columnSum,subst_plusWord,subst_column]

theorem add_lt (p N s a b : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] lt (addTuples p N s a b) (volume p N s) := build_lt _ _ _ _ _ hp hn

theorem add_congr (p N s : PTm n) {a b x y : PTm n}
    (e : Γ ⊢[PRAAx] a ≐ b) (h : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] addTuples p N s a x ≐ addTuples p N s b y := by
  ipra_rw [e,h] using [subst_addTuples]

theorem add_column (p N s a b l j : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hl : Γ ⊢[PRAAx] lt l s) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] column p N (addTuples p N s a b) l j ≐
      plusWord p N (column p N a l j) (column p N b l j) := by
  have e := columnSum_at (Γ := Γ) p N a b l j
  exact (build_column _ _ _ _ _ _ _ hp hl hj
    (lt_congr e.eqSymm (.eqRefl _) (padd_lt _ _ _ _ (le_trans Common.one_le_two hp)))).eqTrans e

theorem add_cell (p N s a b l i j : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hl : Γ ⊢[PRAAx] lt l s) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell p N (addTuples p N s a b) l i j ≐
      rem (cell p N a l i j + cell p N b l i j) p := by
  refine (column_digit _ _ _ _ _ _ hp hi).eqSymm.eqTrans ?_
  ipra_rw [add_column _ _ _ _ _ _ _ hp hl hj] using [subst_digit]
  refine (padd_coef _ _ _ _ (le_trans Common.one_le_two hp) hi).eqTrans ?_
  exact congrAp2 remF (congrAdd (column_digit _ _ _ _ _ _ hp hi)
    (column_digit _ _ _ _ _ _ hp hi)) (.eqRefl _)

#print axioms add_column
#print axioms add_cell

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
