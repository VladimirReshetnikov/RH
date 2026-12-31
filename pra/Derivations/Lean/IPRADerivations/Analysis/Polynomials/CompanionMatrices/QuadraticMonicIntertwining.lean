import IPRADerivations.Algebra.QuadraticTileIntertwining
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.QuadraticMonicBlocks
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.QuadraticMonicCommutation

/-! # Scalar polynomial actions through a rectangular regular matrix

Each tile consists of two multiplication matrices in the same
monic quotient. Commutation with a scalar action on each tile
therefore gives an intertwining identity for the entire array. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 27000

namespace LeanProofs.IPRA.Analysis.QuadraticMonicBlocks

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicRowsIntegerCompanion
  (integerRows subst_integerRows)
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ)
open LeanProofs.IPRA.QBody (qt_trans diagonal diagonalArgs tile tileArgs tile_at tile_step
  intertwines intertwiningRow)
open RationalMonicAction (action subst_action signedMatrix subst_signedMatrix)
open RationalSignedPowerBasis (polynomial)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem regular_tile (A : QBody) (F m V x i j : PTm n) (hf : Γ ⊢[PRAAx] integerRows F m zero) :
    Γ ⊢[PRAAx] representsPair (tile (regular A)) m (signedMatrix A.re F m (pairT (i*V+j) x))
      (signedMatrix A.im F m (pairT (i*V+j) x)) (tileArgs m i j (regularArgs F m V x)) := by
  unfold representsPair
  ipra_enter [hh,hk] with [hf] using [subst_integerRows,subst_signedMatrix,tileArgs,regularArgs,subst_pairT]
  ipra_scope [h,k] _ Δ shifting [F,m,V,x,i,j]
  exact block_encodes A F' m' h k (pairT (i'*V'+j') x') _ hf hh hk
    (qt_trans (tile_at (regular A) m' i' j' (regularArgs F' m' V' x') h k)
      (regular_at A F' m' V' x' i' j' h k hh hk))

theorem regular_intertwines (D A : QBody) (a b : ZT n) (F G m U V z x : PTm n)
    (hf : Γ ⊢[PRAAx] integerRows F m zero)
    (hd : Γ ⊢[PRAAx] representsScalar D m (action F G m) z) :
    Γ ⊢[PRAAx] intertwines (diagonal D) (regular A) (diagonal D) a b (U*m) (V*m)
      (diagonalArgs m z) (regularArgs F m V x) (diagonalArgs m z) := by
  unfold intertwines intertwiningRow
  ipra_enter [hs,ht] with [hf,hd] using [subst_integerRows,subst_representsScalar,subst_action,
    diagonalArgs,regularArgs,subst_pairT]
  ipra_scope [s,t] _ Δ shifting [F,G,m,U,V,z,x]
  let y := pairT (quo s m'*V'+quo t m') x'
  refine tile_step D (regular A) (liftZ (liftZ a)) (liftZ (liftZ b)) U' V' m' z'
    (regularArgs F' m' V' x') s t hs ht ?_
  exact commute_at D (tile (regular A)) _ _ F' G' (polynomial A.re m' y) (polynomial A.im m' y)
    m' _ _ z' _ (ZB.rowMajor_index U' m' s hs).andE₂.andE₁
    (ZB.rowMajor_index V' m' t ht).andE₂.andE₁ hd (regular_tile A F' m' V' x' _ _ hf)

#print axioms regular_tile
#print axioms regular_intertwines

end LeanProofs.IPRA.Analysis.QuadraticMonicBlocks
