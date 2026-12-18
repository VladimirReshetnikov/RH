import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovDisjoint

/-! The (t+1,j) entry of UX vanishes. In YU that entry is
the t-th chain unit times U(t,j). This recovers the next
zero without separate powers of X on the extra columns. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem matrix_cell (U X Y : PTm 3) (p N z x i j : PTm n)
    (a : Γ ⊢[PRAAx] intertwines U X Y p N z x)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] rem (dot (rowB U) (colB X) N (pairT i x) (pairT j z)) p ≐
      rem (dot (rowB Y) (colB U) N (pairT i x) (pairT j x)) p := by
  have h : Γ ⊢[PRAAx] rowEq U X Y p N z x i := by
    ipra_elim a at i with [hi] using [intertwines,subst_rowEq]
  ipra_elim h at j with [hj] using [rowEq,subst_dot]

theorem lower_column (U X Y : PTm 3) (v b h d : PTm 2) (p N L r z x t j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] lt L N)
    (a : Γ ⊢[PRAAx] frame X v h d p N L z) (c : Γ ⊢[PRAAx] fitted Y b h d p N L r x)
    (e : Γ ⊢[PRAAx] intertwines U X Y p N z x)
    (hr : Γ ⊢[PRAAx] le r t) (ht : Γ ⊢[PRAAx] lt t L)
    (prev : Γ ⊢[PRAAx] lowerBlock U h p N L z x (succ t))
    (hj : Γ ⊢[PRAAx] lt j N) (lo : Γ ⊢[PRAAx] le (inst2 h j z) t)
    (off : Γ ⊢[PRAAx] neg (t ≐ j)) :
    Γ ⊢[PRAAx] clearFrom (colB U) p L t (pairT j x) := by
  have level := level_at _ _ _ _ _ _ _ _ a.andE₁ a.andE₂.andE₁ ht
  have above := lower_next _ _ _ _ _ _ _ _ _ prev level hj lo
  have cutX := (flag_at _ _ _ _ _ _ _ _ a.andE₁ ht).andE₂
  have lhs := disjoint _ _ _ _ _ _ _ _ _ _ hp ht prev level (cut_column _ _ _ _ _ _ _ _ cutX hj lo off)
  have pos := lt_of_le_of_lt ht hn
  have rhs := (matrix_cell U X Y _ _ _ _ _ _ e pos hj).eqSymm.eqTrans lhs
  have q := flag_at _ _ _ _ _ _ _ _ c.andE₁.andE₁ ht
  have up := fitted_level _ _ _ _ _ _ _ _ _ _ c ht
  have row := cross_row _ _ _ _ _ _ _ _ q.andE₂ pos (le_congr (.eqRefl _) up.eqSymm (le_refl _))
  have supp := below_cut _ _ _ _ _ _ _ _ _ (fitted_top _ _ _ _ _ _ _ _ _ c) hr above
  have one := one_coordinate _ _ _ _ _ _ _ _ _ _ hp row supp q.andE₁ (le_of_lt pos)
  ipra_rw [eqb_of_eq (Prf.eqRefl (Γ := Γ) (succ t)),one_mul] at one
  have u := unit_at _ _ _ _ _ c.andE₁.andE₂.andE₂.andE₂.andE₂ ht
  exact extend_clear _ _ _ _ _ above (cancel_edge _ _ _ hp u (one.eqSymm.eqTrans rhs))

theorem lower_step (U X Y : PTm 3) (v b h d : PTm 2) (p N L r z x t : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] lt L N)
    (a : Γ ⊢[PRAAx] frame X v h d p N L z) (c : Γ ⊢[PRAAx] fitted Y b h d p N L r x)
    (e : Γ ⊢[PRAAx] intertwines U X Y p N z x)
    (hr : Γ ⊢[PRAAx] le r t) (ht : Γ ⊢[PRAAx] lt t L)
    (prev : Γ ⊢[PRAAx] lowerBlock U h p N L z x (succ t)) :
    Γ ⊢[PRAAx] lowerBlock U h p N L z x t := by
  unfold lowerBlock
  ipra_enter [hj,lo,off] with [hp,hn,a,c,e,hr,ht,prev] using [neg,subst_frame,subst_fitted,
    subst_intertwines,subst_lowerBlock,subst_clearFrom]
  exact lower_column _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hn a c e hr ht prev hj lo off

#print axioms lower_step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov
