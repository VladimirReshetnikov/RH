import IPRADerivations.Algebra.QuadraticDiagonalBlocks
import IPRADerivations.Algebra.QuadraticIntertwining
import IPRADerivations.Algebra.QuadraticUnitColumn

/-! # Intertwining a repeated diagonal block

A rectangular matrix intertwines two copies of the block action
when every square tile commutes with that block. If the block
takes the first unit vector to the l-th one, this also recovers
column l of each tile from its first column. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def tile (A : QBody) := bundle (k := 4)
  (A.cell (var 3*var 2+var 1) (var 4*var 2+var 0) (var 5))

def tileArgs (m i j x : PTm n) := pairT m (pairT i (pairT j x))

theorem tile_at (A : QBody) (m i j x h l : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm ((tile A).cell h l (tileArgs m i j x))
      (A.cell (i*m+h) (j*m+l) x) := by
  have e := bundle_at (Γ := Γ) (k := 4)
    (A.cell (var 3*var 2+var 1) (var 4*var 2+var 0) (var 5)) l ![h,m,i,j,x]
  simp only [cell,val,ZB.subst_val,subst_pairT,PTm.subst_mul,PTm.subst_add] at e
  exact e

theorem tile_step (D A : QBody) (a b : ZT n) (U V m z x s t : PTm n)
    (hs : Γ ⊢[PRAAx] lt s (U*m)) (ht : Γ ⊢[PRAAx] lt t (V*m))
    (h : Γ ⊢[PRAAx] intertwiningEntry D (tile A) D a b m m z
      (tileArgs m (quo s m) (quo t m) x) z (rem s m) (rem t m)) :
    Γ ⊢[PRAAx] intertwiningEntry (diagonal D) A (diagonal D) a b (U*m) (V*m)
      (diagonalArgs m z) x (diagonalArgs m z) s t := by
  have i := ZB.rowMajor_index U m s hs
  have j := ZB.rowMajor_index V m t ht
  ipra_rw [i.andE₂.andE₂,j.andE₂.andE₂] using [subst_intertwiningEntry]
  let w := tileArgs m (quo s m) (quo t m) x
  refine qt_trans (product_diagonal_left D A (tile A) a b U m (quo s m) (rem s m)
    (quo t m*m+rem t m) (rem t m) z x w i.andE₁ i.andE₂.andE₁ ?_)
    (qt_trans h (qt_symm (product_diagonal_right A D (tile A) a b V m
      (quo s m*m+rem s m) (rem s m) (quo t m) (rem t m) x z w j.andE₁ j.andE₂.andE₁ ?_)))
  all_goals
    refine .allImpI ?_
    simp only [w,tileArgs,Syn.shift,subst_pairT,PTm.subst_add,PTm.subst_mul]
    exact qt_symm (tile_at _ _ _ _ _ _ _)

theorem recover_column (D A : QBody) (a b : ZT n) (U V m z x s j l : PTm n)
    (hs : Γ ⊢[PRAAx] lt s (U*m)) (hj : Γ ⊢[PRAAx] lt j V) (hl : Γ ⊢[PRAAx] lt l m)
    (h : Γ ⊢[PRAAx] intertwines (diagonal D) A (diagonal D) a b (U*m) (V*m)
      (diagonalArgs m z) x (diagonalArgs m z))
    (d : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      QT.eqFm (D.cell (var 0) (Syn.shift zero) (Syn.shift z)) (selector (ZT.ofNat one) (Syn.shift l) (var 0)))) :
    Γ ⊢[PRAAx] QT.eqFm (product (diagonal D) A a b (U*m) s (j*m+zero) (diagonalArgs m z) x)
      (A.cell s (j*m+l) x) := by
  have h0 := le_trans (Common.one_le_succ _) hl
  have i := ZB.rowMajor_index U m s hs
  let w := tileArgs m (quo s m) j x
  refine qt_trans (intertwines_at _ _ _ _ _ _ _ _ _ _ _ _ h hs (Order.mul_add_lt_mul hj h0))
    (qt_trans (product_diagonal_right A D (tile A) a b V m s (rem s m) j zero x z w hj h0 ?_)
      (qt_trans (product_unit_column (tile A) D a b m (rem s m) zero l w z hl d) ?_))
  · ipra_enter [_hk] with [hs] using [w,tileArgs,subst_pairT,quo,rem,subst_ap2]
    ipra_scope k sh Δ
    have u := (ZB.rowMajor_index (sh U) (sh m) (sh s) hs).andE₂.andE₂
    exact qt_trans (A.cell_congr (sh x) u (.eqRefl _)) (qt_symm (tile_at _ _ _ _ _ _ _))
  · exact qt_trans (tile_at _ _ _ _ _ _ _) (qt_symm (A.cell_congr x i.andE₂.andE₂ (.eqRefl _)))

#print axioms tile_at
#print axioms tile_step
#print axioms recover_column

end LeanProofs.IPRA.QBody
