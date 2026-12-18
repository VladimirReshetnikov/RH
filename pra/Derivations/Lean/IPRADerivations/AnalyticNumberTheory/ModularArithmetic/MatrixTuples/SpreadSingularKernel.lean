import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularDelete

/-! For a normalized kernel vector the summand at the pivot
is the missing matrix entry itself. Use the kernel equation
to compare that summand after matching all the others. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra
open SpreadKrylov

variable {n : ℕ} {Γ : List (Fm PTm n)}

def kernel (A : PTm 3) (v : PTm 2) (p N x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    rem (dot (rowB A) v (Syn.shift N) (pairT (var 0) (Syn.shift x)) (Syn.shift x)) (Syn.shift p) ≐ zero)

ipra_subst kernel [Syn.subst_shift,Syn.shift_subst,rem,subst_ap2]

theorem kernel_at (A : PTm 3) (v : PTm 2) (p N x i : PTm n)
    (h : Γ ⊢[PRAAx] kernel A v p N x) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] rem (dot (rowB A) v N (pairT i x) x) p ≐ zero := by
  ipra_elim h at i with [hi] using [kernel,subst_dot]

theorem summand (A : PTm 3) (v : PTm 2) (i j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (mixed (rowB A) v) j (pairT (pairT i x) x) ≐ inst3 A i j x * inst2 v j x :=
  (mixed_at _ _ _ _ _).eqTrans (congrMul (row_at _ _ _ _) (.eqRefl _))

theorem pivot_term (A : PTm 3) (v : PTm 2) (p N x t i : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] normal v p N x t) :
    Γ ⊢[PRAAx] rem (inst2 (mixed (rowB A) v) t (pairT (pairT i x) x)) p ≐ rem (inst3 A i t x) p := by
  have small := (Division.div_mod_of_lt (Common.pos_of_two_le hp) (x := one) hp).andE₂
  refine (congrAp2 remF (summand _ _ _ _ _) (.eqRefl _)).eqTrans ?_
  exact (rem_mul_congr (Common.pos_of_two_le hp) (.eqRefl _) (h.andE₂.andE₁.eqTrans small.eqSymm)).eqTrans
    (congrAp2 remF ((mul_comm _ _).eqTrans (one_mul _)) (.eqRefl _))

theorem recover_cell (A : PTm 3) (v : PTm 2) (p m x y t i : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i (succ m))
    (hx : Γ ⊢[PRAAx] normal v p (succ m) x t) (hy : Γ ⊢[PRAAx] normal v p (succ m) y t)
    (kx : Γ ⊢[PRAAx] kernel A v p (succ m) x) (ky : Γ ⊢[PRAAx] kernel A v p (succ m) y)
    (same : Γ ⊢[PRAAx] equalMod v p (succ m) x y)
    (e : Γ ⊢[PRAAx] kept A p m x t ≐ kept A p m y t) :
    Γ ⊢[PRAAx] rem (inst3 A i t x) p ≐ rem (inst3 A i t y) p := by
  have ht := hx.andE₁
  have total := (kernel_at _ _ _ _ _ _ kx hi).eqTrans (kernel_at _ _ _ _ _ _ ky hi).eqSymm
  refine (pivot_term A v p _ _ _ i hp hx).eqSymm.eqTrans
    (Prf.eqTrans (sum_pivot _ _ _ _ _ _ hp ht ?_ ?_ total) (pivot_term _ _ _ _ _ _ _ hp hy))
  · unfold equalMod
    ipra_enter [hj] with [hp,hi,ht,e] using [subst_kept]
    ipra_rw [summand,summand] using [subst_inst2,subst_inst3]
    exact rem_mul_congr (Common.pos_of_two_le hp) (kept_before _ _ _ _ _ _ _ _ hp hi ht hj e)
      (same.allOpen.wk.impE (lt_of_lt_of_le hj (le_of_lt ht)))
  · unfold afterEq
    ipra_enter [hj,late] with [hp,hi,e] using [subst_kept]
    ipra_rw [summand,summand] using [subst_inst2,subst_inst3]
    exact rem_mul_congr (Common.pos_of_two_le hp) (kept_after _ _ _ _ _ _ _ _ hp hi hj late e)
      (same.allOpen.wk2.impE hj)

#print axioms recover_cell

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
