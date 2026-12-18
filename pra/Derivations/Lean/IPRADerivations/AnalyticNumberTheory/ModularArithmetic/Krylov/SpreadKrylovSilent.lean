import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovWedge

/-! In the reference basis an auxiliary vector starts at or
below level r with zero at chain position r. Its iterates
cannot reach the terminal coordinate in L-r steps. -/

set_option autoImplicit false
set_option maxHeartbeats 610000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def misses (v h : PTm 2) (p N z t y : PTm n) :=
  supported v h p N z t y ⋏ rem (inst2 v t y) p ≐ zero

ipra_subst misses

theorem stays_below (X : PTm 3) (v h d : PTm 2) (p N z t y f : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] lt t N)
    (a : Γ ⊢[PRAAx] inst2 h t z ≐ t ⋏ cutAt X h d p N z t)
    (b : Γ ⊢[PRAAx] misses v h p N z t y)
    (step : Γ ⊢[PRAAx] rightStep X v p N z y f) :
    Γ ⊢[PRAAx] supported v h p N z t f := by
  unfold supported
  ipra_enter [hi,high] with [hp,hn,a,b] using [subst_cutAt,subst_misses]
  ipra_scope i sh Δ shifting [p]
  have row := cross_row _ _ _ _ _ _ _ _ a.andE₂ hi high
  have read := step.allOpen.wk2.impE hi
  simp only [Syn.shift] at read
  refine read.eqTrans ((one_coordinate _ _ _ _ _ _ _ _ _ _ hp row b.andE₁ a.andE₁ hn).eqTrans ?_)
  have e := b.andE₂.eqTrans (rem_zero p').eqSymm
  exact (rem_mul_congr (Common.pos_of_two_le hp) (.eqRefl _) e).eqTrans
    ((congrAp2 remF (mul_zero _) (.eqRefl _)).eqTrans (rem_zero _))

theorem misses_next (X : PTm 3) (v h d : PTm 2) (p N L z t y f : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] lt L N)
    (a : Γ ⊢[PRAAx] flag X h d p N L z) (l : Γ ⊢[PRAAx] inst2 h L z ≐ L)
    (ht : Γ ⊢[PRAAx] lt t L) (b : Γ ⊢[PRAAx] misses v h p N z t y)
    (step : Γ ⊢[PRAAx] rightStep X v p N z y f) :
    Γ ⊢[PRAAx] misses v h p N z (succ t) f := by
  have e := stays_below _ _ _ _ _ _ _ _ _ _ hp (lt_of_lt_of_le ht (le_of_lt hn))
    (flag_at _ _ _ _ _ _ _ _ a ht) b step
  have edge := level_at X h d _ _ _ _ (succ t) a l ht
  refine .andI ?_ (beyond _ _ _ _ _ _ _ _ e (lt_of_le_of_lt ht hn)
    (le_congr (.eqRefl _) edge.eqSymm (le_refl _)))
  unfold supported
  ipra_enter [hi,high] with [e] using [subst_supported]
  exact beyond _ _ _ _ _ _ _ _ e hi (le_of_lt high)

theorem behind (X : PTm 3) (v h d : PTm 2) (p N r R z j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] lt (r+R) N)
    (a : Γ ⊢[PRAAx] flag X h d p N (r+R) z) (l : Γ ⊢[PRAAx] inst2 h (r+R) z ≐ r+R)
    (c : Γ ⊢[PRAAx] columns X v p N (r+R) z)
    (b : Γ ⊢[PRAAx] misses v h p N z r (pairT zero z)) (hj : Γ ⊢[PRAAx] le j R) :
    Γ ⊢[PRAAx] misses v h p N z (r+j) (pairT j z) := by
  ipra_binduct_upto j using [subst_misses]
  · ipra_rw [add_zero] using [subst_misses]
    exact b
  · ipra_step [ih,hi] with [hp,hn,a,l,hj] using [subst_flag,subst_misses]
    ipra_scope i sh Δ shifting [r,R]
    have h := lt_of_lt_of_le hi hj
    have bound : Δ ⊢[PRAAx] lt i (r'+R'+(r'+R')) :=
      lt_of_lt_of_le h (le_trans (le_add_left _ _) (le_add_right _ _))
    have col := c.allOpen
    simp only [Syn.shift,PTm.subst_add] at col
    have step := col.wk2.impE bound
    ipra_rw [add_succ] using [subst_misses]
    exact misses_next _ _ _ _ _ _ _ _ _ _ _ hp hn a l
      (le_congr (add_succ _ _) (.eqRefl _) (add_le_add_left _ h)) ih step

theorem last_zero (v h : PTm 2) (p N L z t y : PTm n)
    (hn : Γ ⊢[PRAAx] lt L N) (l : Γ ⊢[PRAAx] inst2 h L z ≐ L)
    (m : Γ ⊢[PRAAx] misses v h p N z t y)
    (ht : Γ ⊢[PRAAx] le t L) :
    Γ ⊢[PRAAx] rem (inst2 v L y) p ≐ zero := by
  ipra_cases (lt_or_eq_of_le ht) as [early,last] with [hn,l,m]
  · exact beyond _ _ _ _ _ _ _ _ m.andE₁ hn (lt_congr (.eqRefl _) l.eqSymm early)
  · exact (congrAp2 remF (congrInst2 v last.eqSymm (.eqRefl _)) (.eqRefl _)).eqTrans m.andE₂

theorem delayed (X : PTm 3) (v h d : PTm 2) (p N r R z : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] lt (r+R) N)
    (a : Γ ⊢[PRAAx] flag X h d p N (r+R) z) (l : Γ ⊢[PRAAx] inst2 h (r+R) z ≐ r+R)
    (c : Γ ⊢[PRAAx] columns X v p N (r+R) z)
    (b : Γ ⊢[PRAAx] misses v h p N z r (pairT zero z)) :
    Γ ⊢[PRAAx] silent v p (r+R) R z := by
  unfold silent
  ipra_enter [hj] with [hp,hn,a,l,c,b] using [subst_flag,subst_columns,subst_misses]
  have fit := Order.le_of_lt_succ hj
  have m := behind X v h d _ _ _ _ _ _ hp hn a l c b fit
  exact last_zero _ _ _ _ _ _ _ _ hn l m (add_le_add_left _ fit)

#print axioms delayed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov
