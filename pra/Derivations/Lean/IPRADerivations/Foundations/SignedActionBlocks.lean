import IPRADerivations.Foundations.SignedActionCongruence

/-! # Reading a signed matrix image in blocks

Group the L N output entries into L rows of width N. The row and
offset select the original matrix row j N + i. Changing representatives
of the matrix and input modulo K preserves every output row. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.ZB

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def blockArgs (N W p x : PTm n) := pairT N (actionArgs W p x)

def blockAction (R f : ZB) : ZB :=
  bundle (k := 2) ((action R f).val (var 1 * var 2 + var 0) (var 3))

def blockMod (f g : ZB) (L N x y K : PTm n) := matrixMod f g L N x y K

ipra_subst blockArgs [subst_pairT,subst_actionArgs]
ipra_subst blockMod [subst_matrixMod]

theorem block_at (R f : ZB) (N W p x j i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((blockAction R f).val i (pairT j (blockArgs N W p x)))
      ((action R f).val (j*N+i) (actionArgs W p x)) := by
  have e := bundle_at (Γ := Γ) (k := 2)
    ((action R f).val (var 1 * var 2 + var 0) (var 3)) i ![j,N,actionArgs W p x]
  simp only [subst_val,PTm.subst_add,PTm.subst_mul] at e
  exact e

theorem block_mod (R U f h : ZB) (L N W p q x y K : PTm n)
    (hk : Γ ⊢[PRAAx] le one K)
    (ha : Γ ⊢[PRAAx] matrixMod R U (L*N) W p q K)
    (hb : Γ ⊢[PRAAx] sameMod f h W x y K) :
    Γ ⊢[PRAAx] blockMod (blockAction R f) (blockAction U h) L N
      (blockArgs N W p x) (blockArgs N W q y) K := by
  have m := action_mod R U f h _ _ _ _ _ _ _ hk ha hb
  unfold blockMod matrixMod sameMod
  ipra_enter [hj,hi] with [hk,m] using [subst_blockArgs,subst_pairT,subst_sameMod,subst_actionArgs]
  exact (remainder_congr hk (block_at R f _ _ _ _ _ _)).eqTrans
    ((sameMod_at m (Order.mul_add_lt_mul hj hi)).eqTrans
      (remainder_congr hk (block_at U h _ _ _ _ _ _)).eqSymm)

#print axioms subst_blockArgs
#print axioms subst_blockMod
#print axioms block_at
#print axioms block_mod

end LeanProofs.IPRA.ZB
