import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovArrival

/-! Transfer orbit relations through a change of coordinates U.
Only U X = Y U is used, so the same proof works for every
intertwiner, including a singular one. -/

set_option autoImplicit false
set_option maxHeartbeats 580000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def image (U : PTm 3) (v b : PTm 2) (p N z y t : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    rem (inst2 b (var 0) (Syn.shift t)) (Syn.shift p) ≐
    rem (dot (rowB U) v (Syn.shift N) (pairT (var 0) (Syn.shift z)) (Syn.shift y)) (Syn.shift p))

def rowEq (U X Y : PTm 3) (p N z s i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    rem (dot (rowB U) (colB X) (Syn.shift N) (pairT (Syn.shift i) (Syn.shift s))
      (pairT (var 0) (Syn.shift z))) (Syn.shift p) ≐
    rem (dot (rowB Y) (colB U) (Syn.shift N) (pairT (Syn.shift i) (Syn.shift s))
      (pairT (var 0) (Syn.shift s))) (Syn.shift p))

def intertwines (U X Y : PTm 3) (p N z s : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    rowEq U X Y (Syn.shift p) (Syn.shift N) (Syn.shift z) (Syn.shift s) (var 0))

ipra_subst image [Syn.subst_shift,Syn.shift_subst,rem,subst_ap2]
ipra_subst rowEq [Syn.subst_shift,Syn.shift_subst,rem,subst_ap2]
ipra_subst intertwines [Syn.subst_shift,Syn.shift_subst]

theorem expand_image (U : PTm 3) (w v b : PTm 2) (p N z x y t : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] image U v b p N z y t) :
    Γ ⊢[PRAAx] rem (dot w b N x t) p ≐
      rem (ap2 (sumF (pB (triple U w v))) N (pairT N (state z x y))) p := by
  refine Prf.eqTrans ?_ (congrAp2 remF (fubini _ _ _ _) (.eqRefl _))
  refine rem_sum_congr _ _ _ _ _ (Common.pos_of_two_le hp) ?_
  ipra_enter [hi] with [hp] using [subst_state]
  ipra_rw [mixed_at, right_at] using [subst_dot,subst_inst2]
  exact rem_mul_congr (Common.pos_of_two_le hp) (.eqRefl _) (h.allOpen.wk.impE hi)

theorem apply_row (U X Y : PTm 3) (v b : PTm 2) (p N z s i y t u : PTm n)
    (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] rowEq U X Y p N z s i)
    (a : Γ ⊢[PRAAx] rightStep X v p N z y t)
    (k : Γ ⊢[PRAAx] image U v b p N s y u) :
    Γ ⊢[PRAAx] rem (dot (rowB U) v N (pairT i s) t) p ≐
      rem (dot (rowB Y) b N (pairT i s) u) p := by
  refine (expand_image X _ v _ _ _ _ _ y _ hp a).eqTrans
    (Prf.eqTrans ?_ (expand_image U _ v _ _ _ _ _ y _ hp k).eqSymm)
  refine rem_sum_congr _ _ _ _ _ (Common.pos_of_two_le hp) ?_
  ipra_enter [hj] with [hp] using [subst_state]
  ipra_rw [left_at, left_at] using [subst_dot,subst_inst2]
  exact rem_mul_congr (Common.pos_of_two_le hp) (h.allOpen.wk.impE hj) (.eqRefl _)

theorem transfer_step (U X Y : PTm 3) (v b : PTm 2) (p N z s y t u f : PTm n)
    (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] intertwines U X Y p N z s)
    (a : Γ ⊢[PRAAx] rightStep X v p N z y t)
    (k : Γ ⊢[PRAAx] image U v b p N s y u)
    (m : Γ ⊢[PRAAx] image U v b p N s t f) :
    Γ ⊢[PRAAx] rightStep Y b p N s u f := by
  unfold rightStep
  ipra_enter [hi] with [hp,a,k] using [subst_image,subst_rightStep,subst_dot]
  exact (m.allOpen.wk.impE hi).eqTrans (apply_row U X Y _ _ _ _ _ _ _ _ _ _ hp
    (h.allOpen.wk.impE hi) a k)

#print axioms transfer_step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov
