import IPRADerivations.DiophantineNumberTheory.QuadraticTracePairing
import IPRADerivations.Foundations.SignedBlockDiagonal
import IPRADerivations.Foundations.SignedBlockDot
import IPRADerivations.Foundations.SignedDotExpansion

/-! # The quadratic trace numerator of a block diagonal form

Stack the two coordinate arrays in slot order. With block j of
the matrix equal to wⱼ R, the numerator is the sum of the slot
numerators weighted by w. No division is used. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing

open_ipra
open LeanProofs.IPRA.ZB
  (action actionArgs dot dot_action stacked stacked_at weightedBlocks weighted_action weighted_symmetric
   blockParams blocks_dot dot_block_scale rowPair rowPairArgs row_pair_at subst_rowPairArgs dot_expansion)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def numArgs (N p T x y : PTm n) := pairT N (pairT p (pairT T (pairT x y)))

def numerators (R f g : ZB) : ZB :=
  ZB.bundle (k := 4) (numerator R f g (var 1) (var 2) (var 3)
    (pairT (var 0) (var 4)) (pairT (var 0) (var 5)))

ipra_subst numArgs

theorem numerator_at (R f g : ZB) (N p T x y j : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((numerators R f g).val j (numArgs N p T x y))
      (numerator R f g N p T (pairT j x) (pairT j y)) := by
  have t := ZB.bundle_at (Γ := Γ) (k := 4) (numerator R f g (var 1) (var 2) (var 3)
    (pairT (var 0) (var 4)) (pairT (var 0) (var 5))) j ![N,p,T,x,y]
  rw [subst_numerator,subst_pairT,subst_pairT] at t
  exact t

theorem weighted_dot (R f g w : ZB) (L N p x y z : PTm n) :
    Γ ⊢[PRAAx] ZT.eq
      (dot (action (weightedBlocks R w) (stacked f)) (stacked g) (L*N)
        (actionArgs (L*N) (blockParams N p z) (pairT N x)) (pairT N y))
      (dot w (rowPair R f g) L z (rowPairArgs N p x y)) := by
  refine blocks_dot _ _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [hj] using [blockParams,ZB.subst_actionArgs,subst_pairT,subst_rowPairArgs]
  ipra_scope j sh Δ
  refine ZT.eq_trans (dot_block_scale _ _ (action R f) g j (sh N) _ _
    (actionArgs (sh N) (sh p) (pairT j (sh x))) (pairT j (sh y)) (w.val j (sh z)) ?_ ?_) ?_
  · ipra_enter [hi] with [hj] using [blockParams,ZB.subst_actionArgs,subst_pairT,ZB.subst_val]
    exact weighted_action R f w _ _ _ _ _ _ _ hj hi
  · ipra_enter [hi] using [subst_pairT]
    exact stacked_at g _ _ _ _ hi
  · apply ZT.derive
    rw [ZT.toZ_mul,ZT.toZ_mul]
    exact congrArg (ZT.toZ Δ (w.val j (sh z)) * ·)
      (ZT.toZ_eq (row_pair_at (Γ := Δ) R f g (sh N) (sh p) (sh x) (sh y) j)).symm

private theorem expand_at (R f g : ZB) (N p T x y j : PTm n)
    (hr : Γ ⊢[PRAAx] ZB.symmetric R N p) :
    let a := rowPairArgs N p x y
    Γ ⊢[PRAAx] ZT.eq ((numerators R f g).val j (numArgs N p T x y))
      ((rowPair R f f).val j a + (rowPair R f g).val j a + ZT.ofNat T * (rowPair R g g).val j a) := by
  intro a
  ipra_zlc [a,numerator] numerator_at R f g N p T x y j - row_pair_at R f f N p x y j -
    row_pair_at R f g N p x y j + 𝔞 T * (dot_action R g g N p (pairT j x) (pairT j y) hr -
      row_pair_at R g g N p x y j)

theorem weighted_numerator (R f g w : ZB) (L N p T x y z : PTm n)
    (hr : Γ ⊢[PRAAx] ZB.symmetric R N p) :
    Γ ⊢[PRAAx] ZT.eq
      (numerator (weightedBlocks R w) (stacked f) (stacked g) (L*N) (blockParams N p z)
        T (pairT N x) (pairT N y))
      (dot w (numerators R f g) L z (numArgs N p T x y)) := by
  let a := rowPairArgs N p x y
  have e := dot_expansion w (rowPair R f f) (rowPair R f g) (rowPair R g g) (numerators R f g)
    L z a a a (numArgs N p T x y) (ZT.ofNat T) (by
      unfold a
      ipra_enter [_hj] with [hr] using [subst_numArgs,subst_rowPairArgs,ZB.subst_symmetric,ZT.subst_ofNat]
      exact expand_at R f g _ _ _ _ _ _ hr)
  have b := dot_action (weightedBlocks R w) (stacked g) (stacked g) (L*N)
    (blockParams N p z) (pairT N x) (pairT N y) (weighted_symmetric R w N L p z hr)
  ipra_zlc [a,numerator] weighted_dot R f f w L N p x y z + weighted_dot R f g w L N p x y z +
    𝔞 T * (b + weighted_dot R g g w L N p x y z) - e

#print axioms numerator_at
#print axioms weighted_dot
#print axioms weighted_numerator

end LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing
