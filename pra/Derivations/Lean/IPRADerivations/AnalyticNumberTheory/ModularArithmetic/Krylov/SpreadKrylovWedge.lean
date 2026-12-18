import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovDescent

/-! Fix a cut r and let the last chain coordinate be L=r+R.
If its observations vanish at times 0 through R, all chain
coordinates r through L must vanish at time zero. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def silent (v : PTm 2) (p L R z : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift R)) ⟶
    rem (inst2 v (Syn.shift L) (pairT (var 0) (Syn.shift z))) (Syn.shift p) ≐ zero)

def wedge (v : PTm 2) (p L r z q : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift q)) ⟶
    clearFrom v (Syn.shift p) (Syn.shift L) (Syn.shift r+Syn.shift q) (pairT (var 0) (Syn.shift z)))

ipra_subst silent [Syn.subst_shift,Syn.shift_subst,rem,subst_ap2]
ipra_subst wedge [Syn.subst_shift,Syn.shift_subst]

theorem start (v : PTm 2) (p r R z : PTm n)
    (obs : Γ ⊢[PRAAx] silent v p (r+R) R z) :
    Γ ⊢[PRAAx] wedge v p (r+R) r z R := by
  unfold wedge
  ipra_enter [hj] using [subst_clearFrom]
  have e := obs.allOpen.wk.impE hj
  simp only [Syn.shift,PTm.subst_add] at e
  unfold clearFrom
  ipra_enter [hi,lo] with [e]
  ipra_rw [le_antisymm (Order.le_of_lt_succ hi) lo] using [subst_inst2]
  exact e

theorem adjacent (v : PTm 2) (p L r z q j : PTm n)
    (a : Γ ⊢[PRAAx] wedge v p L r z (succ q))
    (hj : Γ ⊢[PRAAx] le j (succ q)) :
    Γ ⊢[PRAAx] clearFrom v p L (succ (r+q)) (pairT j z) := by
  have m : Γ ⊢[PRAAx] clearFrom v p L (r+succ q) (pairT j z) := by
    ipra_elim a at j with [Order.lt_succ_of_le hj] using [wedge,subst_clearFrom]
  ipra_rw [add_succ] at m using [subst_clearFrom]
  exact m

theorem shrink (X : PTm 3) (v h d : PTm 2) (p N L r z q : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] lt L N)
    (a : Γ ⊢[PRAAx] flag X h d p N L z) (l : Γ ⊢[PRAAx] inst2 h L z ≐ L)
    (u : Γ ⊢[PRAAx] units d p L z) (top : Γ ⊢[PRAAx] topLevels h N L r z)
    (c : Γ ⊢[PRAAx] columns X v p N L z)
    (hq : Γ ⊢[PRAAx] lt (r+q) L) (prev : Γ ⊢[PRAAx] wedge v p L r z (succ q)) :
    Γ ⊢[PRAAx] wedge v p L r z q := by
  unfold wedge
  ipra_enter [hj] with [hp,hn,a,l,u,top,hq,prev] using [subst_flag,subst_units,
    subst_topLevels,subst_clearFrom,subst_wedge]
  ipra_scope j sh Δ shifting [L]
  have bound : Δ ⊢[PRAAx] lt j (L'+L') := by
    have small := lt_of_le_of_lt (le_trans (Order.le_of_lt_succ hj) (le_add_left _ _)) hq
    exact lt_of_lt_of_le small (le_add_right _ _)
  have e := c.allOpen.wk.impE bound
  exact descend X v h d _ _ _ _ _ _ _ _ hp hn a l u top (le_add_right _ _) hq e
    (adjacent _ _ _ _ _ _ _ prev (le_of_lt hj)) (adjacent _ _ _ _ _ _ _ prev hj)

theorem backwards (X : PTm 3) (v h d : PTm 2) (p N r R z i : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] lt (r+R) N)
    (a : Γ ⊢[PRAAx] flag X h d p N (r+R) z) (l : Γ ⊢[PRAAx] inst2 h (r+R) z ≐ r+R)
    (u : Γ ⊢[PRAAx] units d p (r+R) z) (top : Γ ⊢[PRAAx] topLevels h N (r+R) r z)
    (c : Γ ⊢[PRAAx] columns X v p N (r+R) z)
    (obs : Γ ⊢[PRAAx] silent v p (r+R) R z) (hi : Γ ⊢[PRAAx] le i R) :
    Γ ⊢[PRAAx] wedge v p (r+R) r z (monus R i) := by
  ipra_binduct_upto i using [subst_wedge,subst_clearFrom]
  · ipra_rw [monus_zero] using [subst_wedge]
    exact start _ _ _ _ _ obs
  · ipra_step [ih,hj] with [hp,hn,a,l,u,top,c,hi] using [subst_flag,subst_units,subst_topLevels,
      subst_columns,subst_wedge]
    ipra_scope j sh Δ shifting [r,R]
    have small := lt_of_lt_of_le hj hi
    have fit : Δ ⊢[PRAAx] lt (r'+monus R' (succ j)) (r'+R') :=
      le_congr (add_succ _ _) (.eqRefl _) (add_le_add_left _ (Common.monus_succ_lt _ _ small))
    ipra_rw [Common.monus_succ_of_lt small] at ih using [subst_wedge]
    exact shrink _ _ _ _ _ _ _ _ _ _ hp hn a l u top c fit ih

theorem recover_zeros (X : PTm 3) (v h d : PTm 2) (p N r R z : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] lt (r+R) N)
    (a : Γ ⊢[PRAAx] flag X h d p N (r+R) z) (l : Γ ⊢[PRAAx] inst2 h (r+R) z ≐ r+R)
    (u : Γ ⊢[PRAAx] units d p (r+R) z) (top : Γ ⊢[PRAAx] topLevels h N (r+R) r z)
    (c : Γ ⊢[PRAAx] columns X v p N (r+R) z)
    (obs : Γ ⊢[PRAAx] silent v p (r+R) R z) :
    Γ ⊢[PRAAx] clearFrom v p (r+R) r (pairT zero z) := by
  have e := backwards X v h d p N r R z R hp hn a l u top c obs (le_refl R)
  ipra_rw [monus_self] at e using [subst_wedge]
  have y : Γ ⊢[PRAAx] clearFrom v p (r+R) (r+zero) (pairT zero z) := by
    ipra_elim e at zero with [zero_lt_succ zero] using [wedge,subst_clearFrom]
  ipra_rw [add_zero] at y using [subst_clearFrom]
  exact y

#print axioms recover_zeros

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov
