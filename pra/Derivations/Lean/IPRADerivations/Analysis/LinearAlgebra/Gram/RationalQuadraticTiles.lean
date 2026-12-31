import IPRADerivations.Algebra.QuadraticTileIntertwining
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticActionVector

/-! # Passing between rational blocks and quadratic tiles

Each quadratic entry represents two consecutive rows and columns.
A tile of width m therefore occupies one square block of width m·2. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ)
open LeanProofs.IPRA.QBody (tile tileArgs tile_at)
open RationalBlockSchur (blk subst_blk)
open RationalLocalDefect (matEq_nested_subMat subMat_congr_args)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {r c m : PTm n}

theorem RationalBlockSchur.nested_blk (D i j k : PTm n)
    (hr : Γ ⊢[PRAAx] lt r m) (hc : Γ ⊢[PRAAx] lt c m) :
    Γ ⊢[PRAAx] matEq (blk (blk D i j (m*k)) r c k) (blk D (i*m+r) (j*m+c) k) k k := by
  unfold blk
  refine matEq_trans (matEq_nested_subMat _ _ _ _ _ _ _ _ _
    (Order.mul_add_le_mul_of_lt hr) (Order.mul_add_le_mul_of_lt hc)) ?_
  exact matEq_of_eq (subMat_congr_args (.eqRefl _) (by ipra_ring) (by ipra_ring)
    (.eqRefl _) (.eqRefl _))

namespace RationalQuadratic

variable {P : QBody} {a b : ZT n} {D x M N i j : PTm n}

theorem action_matrix_eq (grid : Γ ⊢[PRAAx] actionGrid P a b D x M N) :
    Γ ⊢[PRAAx] matEq D (actionMatrix P a b M N x) (M*two) (N*two) := by
  refine action_agrees grid (action_matrix_grid _ _ _ _ _ _) ?_
  unfold QBody.agrees QBody.agreesRow
  ipra_enter [_hr,_hc] using [QBody.subst_agreesEntry]
  exact QBody.qt_refl

def actionTile (P : QBody) (a b : ZT n) (D m x i j : PTm n) :=
  actionGrid (tile P) a b (blk D i j (m*two)) (tileArgs m i j x) m m

def actionTileRow (P : QBody) (a b : ZT n) (D m x N i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ actionTile P (liftZ a) (liftZ b)
    (Syn.shift D) (Syn.shift m) (Syn.shift x) (Syn.shift i) (var 0))

def actionTiles (P : QBody) (a b : ZT n) (D m x M N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶ actionTileRow P (liftZ a) (liftZ b)
    (Syn.shift D) (Syn.shift m) (Syn.shift x) (Syn.shift N) (var 0))

ipra_subst actionTile [subst_actionGrid,subst_blk,tileArgs,subst_pairT]
ipra_subst actionTileRow [subst_actionTile,liftZ,ZT.subst_up_shift]
ipra_subst actionTiles [subst_actionTileRow,liftZ,ZT.subst_up_shift]

theorem action_tile_of_grid (grid : Γ ⊢[PRAAx] actionGrid P a b D x (M*m) (N*m))
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] actionTile P a b D m x i j := by
  unfold actionTile actionGrid actionRow
  ipra_enter [hr,hc] with [grid,hi,hj] using [subst_actionGrid,subst_actionEntry,subst_blk,
    tileArgs,subst_pairT]
  unfold actionEntry
  exact matEq_trans (RationalBlockSchur.nested_blk _ _ _ _ hr hc)
    (matEq_trans (action_at grid (Order.mul_add_lt_mul hi hr) (Order.mul_add_lt_mul hj hc))
      (matEq_of_eq (normAction_congr _ _ (tile_at _ _ _ _ _ _ _)).eqSymm))

theorem action_tile_at (tiles : Γ ⊢[PRAAx] actionTiles P a b D m x M N)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] actionTile P a b D m x i j := by
  ipra_elim tiles at i with [hi] using [actionTiles,subst_actionTileRow,liftZ,ZT.subst_inst_shift]
    at j with [hj] using [actionTileRow,subst_actionTile,liftZ,ZT.subst_inst_shift]

theorem action_of_tiles (tiles : Γ ⊢[PRAAx] actionTiles P a b D m x M N) :
    Γ ⊢[PRAAx] actionGrid P a b D x (M*m) (N*m) := by
  unfold actionGrid actionRow
  ipra_enter [hr,hc] with [tiles] using [subst_actionTiles,subst_actionEntry]
  ipra_scope [s,t] sh Δ shifting [M,N,m,D,x]
  have u := ZB.rowMajor_index M' m' s hr
  have v := ZB.rowMajor_index N' m' t hc
  have g := action_tile_at tiles u.andE₁ v.andE₁
  ipra_rw [u.andE₂.andE₂,v.andE₂.andE₂] using [subst_actionEntry]
  unfold actionEntry
  exact matEq_trans (matEq_symm (RationalBlockSchur.nested_blk _ _ _ _ u.andE₂.andE₁ v.andE₂.andE₁))
    (matEq_trans (action_at g u.andE₂.andE₁ v.andE₂.andE₁)
      (matEq_of_eq (normAction_congr _ _ (tile_at P m' _ _ x' _ _))))

#print axioms RationalBlockSchur.nested_blk
#print axioms action_matrix_eq
#print axioms action_tile_of_grid
#print axioms action_tile_at
#print axioms action_of_tiles

end RationalQuadratic
end LeanProofs.IPRA.Analysis
