import IPRADerivations.Algebra.QuadraticBlockAdjoint
import IPRADerivations.Algebra.QuadraticGramInverse

/-! # Testing an adjoint one block at a time

An entry of the adjoint identity for two weighted block forms
only involves two tiles and the corresponding weights. This
reduction works over a composite modulus with nonunit weights. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (scale liftZ subst_args)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (subst_remainder)
open LeanProofs.IPRA.ZB (weightedBlocks blockParams subst_blockParams rowMajor_index)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem product_indices (A B : QBody) (a b : ZT n) (N x y : PTm n) {i j s t : PTm n}
    (hi : Γ ⊢[PRAAx] i ≐ s) (hj : Γ ⊢[PRAAx] j ≐ t) :
    Γ ⊢[PRAAx] QT.eqFm (product A B a b N i j x y) (product A B a b N s t x y) :=
  qt_trans (qt_symm (mul_at _ _ _ _ _ _ _ _ _))
    (qt_trans (cell_congr _ _ hi hj) (mul_at _ _ _ _ _ _ _ _ _))

def tileAdjoint (U V : QBody) (R S r w : ZB) (a b : ZT n) (K N u v p q y z i j h k : PTm n) :=
  congr (scale (r.val j y) (product (tile (conjugateTranspose U)) (integerMatrix R) a b N h k
      (tileArgs N i j (conjArgs b u)) p))
    (scale (w.val i z) (product (integerMatrix S) (tile V) a b N h k q (tileArgs N i j v))) K

theorem adjoint_entry_of_tile (U V : QBody) (R S r w : ZB) (a b : ZT n)
    (K L N u v p q y z s t : PTm n) (hk : Γ ⊢[PRAAx] le one K)
    (hs : Γ ⊢[PRAAx] lt s (L*N)) (ht : Γ ⊢[PRAAx] lt t (L*N))
    (d : Γ ⊢[PRAAx] tileAdjoint U V R S r w a b K N u v p q y z
      (quo s N) (quo t N) (rem s N) (rem t N)) :
    Γ ⊢[PRAAx] congr (product (conjugateTranspose U) (integerMatrix (weightedBlocks R r))
        a b (L*N) s t (conjArgs b u) (blockParams N p y))
      (product (integerMatrix (weightedBlocks S w)) V a b (L*N) s t (blockParams N q z) v) K := by
  have i := rowMajor_index L N s hs
  have j := rowMajor_index L N t ht
  refine congr_trans (congr_of_eq hk (qt_trans
    (product_indices _ _ _ _ _ _ _ i.andE₂.andE₂ j.andE₂.andE₂)
    (product_weighted_right _ _ _ _ _ _ _ _ _ _ _ _ _ _ j.andE₁ j.andE₂.andE₁))) ?_
  exact congr_trans d (congr_symm (congr_of_eq hk (qt_trans
    (product_indices _ _ _ _ _ _ _ i.andE₂.andE₂ j.andE₂.andE₂)
    (product_weighted_left _ _ _ _ _ _ _ _ _ _ _ _ _ _ i.andE₁ i.andE₂.andE₁))))

def tileAdjointRow (U V : QBody) (R S r w : ZB) (a b : ZT n) (K L N u v p q y z s : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift (L*N)) ⟶
    tileAdjoint U V R S r w (liftZ a) (liftZ b) (Syn.shift K) (Syn.shift N) (Syn.shift u)
      (Syn.shift v) (Syn.shift p) (Syn.shift q) (Syn.shift y) (Syn.shift z)
      (Syn.shift (quo s N)) (quo (var 0) (Syn.shift N)) (Syn.shift (rem s N)) (rem (var 0) (Syn.shift N)))

def tileAdjoints (U V : QBody) (R S r w : ZB) (a b : ZT n) (K L N u v p q y z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift (L*N)) ⟶
    tileAdjointRow U V R S r w (liftZ a) (liftZ b) (Syn.shift K) (Syn.shift L) (Syn.shift N)
      (Syn.shift u) (Syn.shift v) (Syn.shift p) (Syn.shift q) (Syn.shift y) (Syn.shift z) (var 0))

ipra_subst tileAdjoint [congr,scale,product,sum,termArgs,subst_remainder,ZB.subst_sum,
  ZB.subst_val,ZT.subst_mul,subst_args,tileArgs,subst_pairT,subst_conjArgs]
ipra_subst tileAdjointRow [subst_tileAdjoint,quo,rem,subst_ap2,liftZ,ZT.subst_up_shift]
ipra_subst tileAdjoints [subst_tileAdjointRow,liftZ,ZT.subst_up_shift]

theorem adjoint_of_tiles (U V : QBody) (R S r w : ZB) (a b : ZT n)
    (K L N u v p q y z : PTm n) (hk : Γ ⊢[PRAAx] le one K)
    (tests : Γ ⊢[PRAAx] tileAdjoints U V R S r w a b K L N u v p q y z) :
    Γ ⊢[PRAAx] adjointMod U V (integerMatrix (weightedBlocks R r)) (integerMatrix (weightedBlocks S w))
      a b K (L*N) u v (blockParams N p y) (blockParams N q z) := by
  unfold adjointMod adjointRow
  ipra_enter [hs,ht] with [hk,tests] using [subst_blockParams,subst_tileAdjoints,subst_conjArgs,liftZ]
  refine adjoint_entry_of_tile U V R S r w _ _ _ _ _ _ _ _ _ _ _ _ _ hk hs ht ?_
  ipra_elim tests at (var 1) with [hs] using [tileAdjoints,subst_tileAdjointRow,ZT.subst_inst_shift]
    at (var 0) with [ht] using [tileAdjointRow,subst_tileAdjoint,quo,rem,subst_ap2,ZT.subst_inst_shift]

#print axioms product_indices
#print axioms adjoint_entry_of_tile
#print axioms adjoint_of_tiles

end LeanProofs.IPRA.QBody
