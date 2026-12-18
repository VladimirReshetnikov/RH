import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularUnmark

/-! Delete column t and store all other entries in row order.
The smaller rectangle has width m when the matrix has size m+1. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra
open SpreadKrylov

variable {n : ℕ} {Γ : List (Fm PTm n)}

def skip (t j : PTm n) := cut j t j (succ j)

def erase (A : PTm 3) : PTm 3 :=
  inst3 A (var 0) (skip (fstT (var 2)) (var 1)) (sndT (var 2))

def kept (A : PTm 3) (p m x t : PTm n) :=
  rectangle (erase A) p (succ m) m (pairT t x)

ipra_subst skip
ipra_subst kept

theorem erase_at (A : PTm 3) (i j t x : PTm n) :
    Γ ⊢[PRAAx] inst3 (erase A) i j (pairT t x) ≐ inst3 A i (skip t j) x := by
  ipra_eval [erase,subst_inst3,subst_skip]
  refine congrInst3 _ (.eqRefl _) ?_ (snd_pair _ _)
  ipra_rw [fst_pair] using [subst_skip]

theorem kept_at (A : PTm 3) (p m x y t i j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i (succ m)) (hj : Γ ⊢[PRAAx] lt j m)
    (e : Γ ⊢[PRAAx] kept A p m x t ≐ kept A p m y t) :
    Γ ⊢[PRAAx] rem (inst3 A i (skip t j) x) p ≐ rem (inst3 A i (skip t j) y) p := by
  have a := cell_at _ _ _ _ _ _ _ _ hp hi hj e
  ipra_rw [erase_at,erase_at] at a using [subst_inst3,subst_skip]
  exact a

theorem kept_before (A : PTm 3) (p m x y t i j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i (succ m))
    (ht : Γ ⊢[PRAAx] lt t (succ m)) (hj : Γ ⊢[PRAAx] lt j t)
    (e : Γ ⊢[PRAAx] kept A p m x t ≐ kept A p m y t) :
    Γ ⊢[PRAAx] rem (inst3 A i j x) p ≐ rem (inst3 A i j y) p := by
  have a := kept_at _ _ _ _ _ _ _ _ hp hi (lt_of_lt_of_le hj (Order.le_of_lt_succ ht)) e
  have index : Γ ⊢[PRAAx] skip t j ≐ j := cut_before _ _ hj
  ipra_rw [index] at a using [subst_inst3]
  exact a

theorem kept_after (A : PTm 3) (p m x y t i j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i (succ m))
    (hj : Γ ⊢[PRAAx] lt j (succ m)) (late : Γ ⊢[PRAAx] lt t j)
    (e : Γ ⊢[PRAAx] kept A p m x t ≐ kept A p m y t) :
    Γ ⊢[PRAAx] rem (inst3 A i j x) p ≐ rem (inst3 A i j y) p := by
  have eq := Common.pos_of_one_le (le_trans (Common.one_le_succ _) late)
  have fit := le_congr eq (.eqRefl _) (Order.le_of_lt_succ hj)
  have lo := Order.le_of_lt_succ (le_congr (.eqRefl _) eq late)
  have index : Γ ⊢[PRAAx] skip t (pred j) ≐ j := (cut_after _ _ lo).eqTrans eq.eqSymm
  have a := kept_at _ _ _ _ _ _ _ _ hp hi fit e
  ipra_rw [index] at a using [subst_inst3]
  exact a

#print axioms kept_before
#print axioms kept_after

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
