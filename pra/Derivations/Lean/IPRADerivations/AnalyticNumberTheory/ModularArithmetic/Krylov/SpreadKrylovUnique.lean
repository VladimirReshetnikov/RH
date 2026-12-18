import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovRow

/-! The chain of test columns and the standard complementary
columns determine every row of the coordinate reader modulo p. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def frame (X : PTm 3) (v h d : PTm 2) (p N L z : PTm n) :=
  flag X h d p N L z ⋏ inst2 h L z ≐ L ⋏ leading v h d p N z zero ⋏
    columns X v p N L z ⋏ units d p L z

def sameTests (w v : PTm 2) (p N L z x y : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift L)) ⟶
    rem (dot w v (Syn.shift N) (Syn.shift x) (pairT (var 0) (Syn.shift z))) (Syn.shift p) ≐
    rem (dot w v (Syn.shift N) (Syn.shift y) (pairT (var 0) (Syn.shift z))) (Syn.shift p))

ipra_subst frame [subst_units]
ipra_subst sameTests [Syn.subst_shift,Syn.shift_subst,rem,subst_ap2]

theorem read_mod (w : PTm 2) (p N x y j : PTm n)
    (h : Γ ⊢[PRAAx] equalMod w p N x y) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] rem (inst2 w j x) p ≐ rem (inst2 w j y) p := by
  ipra_elim h at j with [hj] using [equalMod]

theorem extend_row (w : PTm 2) (p j x y : PTm n)
    (k : Γ ⊢[PRAAx] equalMod w p j x y)
    (last : Γ ⊢[PRAAx] rem (inst2 w j x) p ≐ rem (inst2 w j y) p) :
    Γ ⊢[PRAAx] equalMod w p (succ j) x y := by
  unfold equalMod
  ipra_enter [hi] with [last]
  ipra_cases (Order.lt_succ_cases hi) as [early,hit] with [last]
  · exact k.allOpen.wk2.impE early
  · ipra_rw [hit] using [subst_inst2]
    exact last

theorem recover_chain (X : PTm 3) (v w h d : PTm 2) (p N L z x y : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] lt L N)
    (f : Γ ⊢[PRAAx] frame X v h d p N L z)
    (extra : Γ ⊢[PRAAx] afterEq w p N L x y)
    (obs : Γ ⊢[PRAAx] sameTests w v p N L z x y) :
    Γ ⊢[PRAAx] equalMod w p (succ L) x y := by
  ipra_binduct_upto (succ L) using [subst_equalMod]
  · unfold equalMod
    ipra_enter [hi]
    exact not_succ_le_self _ _ (le_trans (Order.succ_le_succ (zero_le _)) hi)
  · ipra_step [ih,hj] with [hp,hn,f,extra] using [subst_frame,subst_equalMod,subst_afterEq]
    unfold frame at f
    ipra_rcases f as ⟨a,l,b,c,u⟩
    have fit := Order.le_of_lt_succ hj
    have lead := travel _ _ _ _ _ _ _ _ _ hp hn a b c fit
    exact extend_row _ _ _ _ _ ih
      (row_entry _ _ _ _ _ _ _ _ _ _ _ _ hp hn a l u fit lead ih extra (obs.allOpen.wk2.impE hj))

theorem unique_row (X : PTm 3) (v w h d : PTm 2) (p N L z x y : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] lt L N)
    (f : Γ ⊢[PRAAx] frame X v h d p N L z)
    (extra : Γ ⊢[PRAAx] afterEq w p N L x y)
    (obs : Γ ⊢[PRAAx] sameTests w v p N L z x y) :
    Γ ⊢[PRAAx] equalMod w p N x y := by
  have c := recover_chain X v w h d _ _ _ _ _ _ hp hn f extra obs
  unfold equalMod
  ipra_enter [hi] with [c,extra] using [subst_equalMod,subst_afterEq]
  ipra_scope i sh Δ shifting [L]
  ipra_cases (lt_or_le L' i) as [later,early] with [hi,c,extra]
  · exact after_at _ _ _ _ _ _ _ extra hi later
  · exact read_mod _ _ _ _ _ _ c (Order.lt_succ_of_le early)

#print axioms unique_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov
