import IPRADerivations.Algebra.QuadraticIntegerColumn
import IPRADerivations.Algebra.QuadraticProductScale
import IPRADerivations.Algebra.QuadraticTileIntertwining
import IPRADerivations.Foundations.SignedBlockDiagonal

/-! # Multiplication by weighted integer blocks

In a product with a weighted block diagonal, a single tile of the
other matrix suffices to compute an entry. The block weight factors
out on either side, without a symmetry assumption on the block. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ scale)
open LeanProofs.IPRA.ZB (weightedBlocks blockParams subst_blockParams rowMajor_index)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem qt_scale (e : ZT n) {u v : QT n} (h : Γ ⊢[PRAAx] QT.eqFm u v) :
    Γ ⊢[PRAAx] QT.eqFm (scale e u) (scale e v) := by
  refine .andI ?_ ?_
  · ipra_zlc [scale] ZT.toZ Γ e * h.andE₁
  · ipra_zlc [scale] ZT.toZ Γ e * h.andE₂

theorem product_scale_left (A B D : QBody) (a b e : ZT n) (N i j x y z : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      QT.eqFm (A.cell (Syn.shift i) (var 0) (Syn.shift x))
        (scale (liftZ e) (D.cell (Syn.shift i) (var 0) (Syn.shift z))))) :
    Γ ⊢[PRAAx] QT.eqFm (product A B a b N i j x y)
      (scale e (product D B a b N i j z y)) := by
  refine qt_trans (product_flip _ _ _ _ _ _ _ _ _)
    (qt_trans (product_scale_right _ _ D.transpose a b e _ _ _ _ _ z (.allImpI ?_))
      (qt_scale e (qt_symm (product_flip _ _ _ _ _ _ _ _ _))))
  exact qt_trans (A.transpose_at _ _ _)
    (qt_trans h.allImpOpen (qt_scale _ (qt_symm (D.transpose_at _ _ _))))

/-- Either block index gives the same weight on the diagonal. -/
private theorem weighted_cell (R w : ZB) (N p z i h j k t : PTm n)
    (hh : Γ ⊢[PRAAx] lt h N) (hk : Γ ⊢[PRAAx] lt k N)
    (ht : Γ ⊢[PRAAx] i ≐ j ⟶ i ≐ t) :
    Γ ⊢[PRAAx] QT.eqFm
      ((integerMatrix (weightedBlocks R w)).cell (i*N+h) (j*N+k) (blockParams N p z))
      (scale (w.val t z) ((diagonal (integerMatrix R)).cell (i*N+h) (j*N+k) (diagonalArgs N p))) := by
  have d := diagonal_at (integerMatrix R) N p i h j k hh hk
  refine qt_trans ?_ (qt_scale _ (qt_symm d))
  simp only [integerMatrix,cell,val,ZB.val_zero,scale]
  refine .andI (ZT.eq_trans (ZB.weighted_blocks_at R w N p z i h j k hh hk) ?_) ?_
  · ipra_rcases eq_or_ne i j as hit | miss with [ht]
    · apply ZT.derive
      simp only [ZT.toZ_mul,ZT.toZ_ofNat,natEq (eqb_comm j i),
        ZB.toZ_val_congr w (ht.impE hit) (.eqRefl z)]
      ring
    · apply ZT.derive
      simp [ZT.toZ_mul,ZT.toZ_ofNat,natEq (eqb_comm j i),natEq (eqb_of_ne miss)]
  · ipra_lc

theorem product_weighted_right (A : QBody) (R w : ZB) (a b : ZT n)
    (L N i h j k x p z : PTm n) (hj : Γ ⊢[PRAAx] lt j L) (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] QT.eqFm
      (product A (integerMatrix (weightedBlocks R w)) a b (L*N) (i*N+h) (j*N+k) x (blockParams N p z))
      (scale (w.val j z) (product (tile A) (integerMatrix R) a b N h k (tileArgs N i j x) p)) := by
  have d := product_diagonal_right (Γ := Γ) A (integerMatrix R) (tile A) a b L N
    (i*N+h) h j k x p (tileArgs N i j x) hj hk (by
      ipra_enter [_hr] using [tileArgs,subst_pairT]
      exact qt_symm (tile_at _ _ _ _ _ _ _))
  refine qt_trans (product_scale_right _ _ _ _ _ _ _ _ _ _ _ _ ?_) (qt_scale _ d)
  ipra_enter [hr] with [hk] using [subst_blockParams,diagonalArgs,subst_pairT,liftZ,ZB.subst_val]
  ipra_scope r sh Δ shifting [L,N,p,z,j,k]
  have s := rowMajor_index L' N' r hr
  refine qt_trans (cell_congr _ _ s.andE₂.andE₂ (.eqRefl _))
    (qt_trans (weighted_cell R w N' p' z' _ _ j' k' j' s.andE₂.andE₁ hk (.impI .hyp0))
      (qt_scale _ (qt_symm (cell_congr _ _ s.andE₂.andE₂ (.eqRefl _)))))

theorem product_weighted_left (R w : ZB) (A : QBody) (a b : ZT n)
    (L N i h j k p z x : PTm n) (hi : Γ ⊢[PRAAx] lt i L) (hh : Γ ⊢[PRAAx] lt h N) :
    Γ ⊢[PRAAx] QT.eqFm
      (product (integerMatrix (weightedBlocks R w)) A a b (L*N) (i*N+h) (j*N+k) (blockParams N p z) x)
      (scale (w.val i z) (product (integerMatrix R) (tile A) a b N h k p (tileArgs N i j x))) := by
  have d := product_diagonal_left (Γ := Γ) (integerMatrix R) A (tile A) a b L N
    i h (j*N+k) k p x (tileArgs N i j x) hi hh (by
      ipra_enter [_hr] using [tileArgs,subst_pairT]
      exact qt_symm (tile_at _ _ _ _ _ _ _))
  refine qt_trans (product_scale_left _ _ _ _ _ _ _ _ _ _ _ _ ?_) (qt_scale _ d)
  ipra_enter [hr] with [hh] using [subst_blockParams,diagonalArgs,subst_pairT,liftZ,ZB.subst_val]
  ipra_scope r sh Δ shifting [L,N,p,z,i,h]
  have s := rowMajor_index L' N' r hr
  refine qt_trans (cell_congr _ _ (.eqRefl _) s.andE₂.andE₂)
    (qt_trans (weighted_cell R w N' p' z' i' h' _ _ i' hh s.andE₂.andE₁ (.impI (.eqRefl _)))
      (qt_scale _ (qt_symm (cell_congr _ _ (.eqRefl _) s.andE₂.andE₂))))

#print axioms qt_scale
#print axioms product_scale_left
#print axioms product_weighted_right
#print axioms product_weighted_left

end LeanProofs.IPRA.QBody
