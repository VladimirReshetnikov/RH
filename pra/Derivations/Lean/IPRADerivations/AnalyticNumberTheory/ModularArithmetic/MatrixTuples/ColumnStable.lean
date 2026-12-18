import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnInitial

/-! # Products on a stable coordinate subspace

Left multiplication respects equality on a prefix. On the right
one may first truncate the left operand when the right operand
preserves the subspace spanned by the initial coordinate vectors. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadSingular

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N A B S i j : PTm n}

def stable (p N S i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift i) ⟶
    lt (column (Syn.shift p) (Syn.shift N) (Syn.shift S) zero (var 0))
      (pw (Syn.shift p) (Syn.shift i)))

ipra_subst stable [Syn.shift_subst,Syn.subst_shift,subst_column]

theorem stable_at (h : Γ ⊢[PRAAx] stable p N S i) (hj : Γ ⊢[PRAAx] lt j i) :
    Γ ⊢[PRAAx] lt (column p N S zero j) (pw p i) := by
  unfold stable at h
  ipra_elim h at j with [hj] using [subst_column]

theorem stable_full (S N : PTm n) (hp : Γ ⊢[PRAAx] le two p) : Γ ⊢[PRAAx] stable p N S N := by
  unfold stable
  ipra_enter [_hj] with [hp] using [subst_column]
  exact column_lt _ _ _ _ _ hp

theorem initial_congr (p N i : PTm n) (e : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] initial p N A i ≐ initial p N B i := by
  ipra_rw [e] using [subst_initial]

theorem initial_truncated (A : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] initial p N (matrix p N (initial p N A i)) i ≐ initial p N A i := by
  refine initial_ext hp hi ?_
  ipra_enter [hj] with [hp,hi] using [subst_column,subst_matrix,subst_initial]
  exact initial_column _ hp hi hj

theorem initial_mul_left (G : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] le i N)
    (e : Γ ⊢[PRAAx] initial p N A i ≐ initial p N B i) :
    Γ ⊢[PRAAx] initial p N (product p N one G A) i ≐ initial p N (product p N one G B) i := by
  refine initial_ext hp hi ?_
  ipra_enter [hj] with [hp,hi,e] using [subst_column,subst_product,subst_initial]
  have h := lt_of_lt_of_le hj hi
  exact (product_column _ _ _ _ _ _ _ hp (le_refl one) h).eqTrans
    ((image_congr _ _ _ _ (agree_at hp hi e hj)).eqTrans
      (product_column _ _ _ _ _ _ _ hp (le_refl one) h).eqSymm)

theorem initial_stable_product (hf : Γ ⊢[PRAAx] field p N) (hi : Γ ⊢[PRAAx] le i N)
    (ha : Γ ⊢[PRAAx] lt A (volume p N one)) (hs : Γ ⊢[PRAAx] stable p N S i) :
    Γ ⊢[PRAAx] initial p N (product p N one (matrix p N (initial p N A i)) S) i ≐
      initial p N (product p N one A S) i := by
  refine initial_ext hf.andE₁ hi ?_
  ipra_enter [hj] with [hf,hi,ha,hs] using [subst_column,subst_product,subst_initial,subst_matrix,
    subst_field,subst_volume,subst_stable]
  have h := lt_of_lt_of_le hj hi
  exact (product_column _ _ _ _ _ _ _ hf.andE₁ (le_refl one) h).eqTrans
    ((initial_action hf.andE₁ hf.andE₂.andE₁ hi ha (stable_at hs hj)).eqTrans
      (product_column _ _ _ _ _ _ _ hf.andE₁ (le_refl one) h).eqSymm)

#print axioms initial_mul_left
#print axioms initial_stable_product

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
