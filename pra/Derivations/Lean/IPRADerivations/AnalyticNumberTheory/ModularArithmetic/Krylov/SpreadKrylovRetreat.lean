import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovArrival

/-! Recover a zero in coordinate t from a zero one level up
at the next iterate. At and above r, every level strictly
above the cut consists of its single chain coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def topLevels (h : PTm 2) (N L r z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift r) (inst2 h (var 0) (Syn.shift z)) ⟶
    inst2 h (var 0) (Syn.shift z) ≐ var 0 ⋏ le (var 0) (Syn.shift L))

def clearFrom (v : PTm 2) (p L t y : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift L)) ⟶ le (Syn.shift t) (var 0) ⟶
    rem (inst2 v (var 0) (Syn.shift y)) (Syn.shift p) ≐ zero)

ipra_subst topLevels [Syn.subst_shift,Syn.shift_subst]
ipra_subst clearFrom [Syn.subst_shift,Syn.shift_subst,rem,subst_ap2]

theorem cleared (v : PTm 2) (p L t y i : PTm n)
    (a : Γ ⊢[PRAAx] clearFrom v p L t y)
    (hi : Γ ⊢[PRAAx] le t i) (hl : Γ ⊢[PRAAx] le i L) :
    Γ ⊢[PRAAx] rem (inst2 v i y) p ≐ zero := by
  ipra_elim a at i with [Order.lt_succ_of_le hl,hi] using [clearFrom]

theorem below_cut (v h : PTm 2) (p N L r z t y : PTm n)
    (a : Γ ⊢[PRAAx] topLevels h N L r z) (hr : Γ ⊢[PRAAx] le r t)
    (b : Γ ⊢[PRAAx] clearFrom v p L (succ t) y) :
    Γ ⊢[PRAAx] supported v h p N z t y := by
  unfold supported
  ipra_enter [hi,high] with [hr,b] using [subst_clearFrom]
  have e := (a.allOpen.wk2.impE hi).impE (lt_of_le_of_lt hr high)
  exact cleared _ _ _ _ _ _ b (lt_congr (.eqRefl _) e.andE₁ high) e.andE₂

theorem cancel_edge (p a x : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (u : Γ ⊢[PRAAx] gcd a p ≐ one) (b : Γ ⊢[PRAAx] rem (a*x) p ≐ zero) :
    Γ ⊢[PRAAx] rem x p ≐ zero := by
  have e := (Euler.rem_mul_rem hp a x).eqTrans (b.eqTrans (rem_zero p).eqSymm)
  refine (PowerResidue.res_unique hp u (Euler.rem_lt hp x) e).eqTrans ?_
  unfold PowerResidue.res
  ipra_rw [mul_zero,rem_zero]

theorem back_one (X : PTm 3) (v h d : PTm 2) (p N z t y f : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] lt (succ t) N)
    (a : Γ ⊢[PRAAx] inst2 h t z ≐ t ⋏ cutAt X h d p N z t)
    (e : Γ ⊢[PRAAx] inst2 h (succ t) z ≐ succ t)
    (u : Γ ⊢[PRAAx] gcd (inst2 d t z) p ≐ one)
    (b : Γ ⊢[PRAAx] supported v h p N z t y)
    (step : Γ ⊢[PRAAx] rightStep X v p N z y f)
    (last : Γ ⊢[PRAAx] rem (inst2 v (succ t) f) p ≐ zero) :
    Γ ⊢[PRAAx] rem (inst2 v t y) p ≐ zero := by
  have row := cross_row _ _ _ _ _ _ _ _ a.andE₂ hn (le_congr (.eqRefl _) e.eqSymm (le_refl _))
  have test : Γ ⊢[PRAAx] rem (inst2 v (succ t) f) p ≐
      rem (dot (rowB X) v N (pairT (succ t) z) y) p := by
    ipra_elim step at (succ t) with [hn] using [rightStep,subst_dot]
  have value := test.eqTrans (one_coordinate _ _ _ _ _ _ _ _ _ _ hp row b a.andE₁ (le_of_lt hn))
  ipra_rw [eqb_of_eq (Prf.eqRefl (Γ := Γ) (succ t)),one_mul] at value
  exact cancel_edge _ _ _ hp u (value.eqSymm.eqTrans last)

#print axioms back_one
#print axioms below_cut

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov
