import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameFactor
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBlockKrylovPrefix

/-! # A Krylov frame becomes stable when the first block lies in its image -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N b i A L : PTm n}

def previousBlocks (p b i L : PTm n) :=
  horizontal p (b*succ i) b L (headIn p (b*i) b)

ipra_subst previousBlocks [subst_horizontal,subst_headIn]

theorem previousBlocks_mul (hp : Γ ⊢[PRAAx] le two p) (hb : Γ ⊢[PRAAx] le b N)
    (hl : Γ ⊢[PRAAx] lt L (size p (b*succ i) b))
    (e : Γ ⊢[PRAAx] mul p N (b*succ i) b (mul p N N (b*succ i) A (blockKrylov p N b A (succ i))) L ≐
      headIn p b (monus N b)) :
    let k := b*succ i
    let P := blockKrylov p N b A (succ i)
    Γ ⊢[PRAAx] mul p N k k (mul p N N k A P) (previousBlocks p b i L) ≐ P := by
  have u := le_trans Common.one_le_two hp
  refine (mul_horizontal _ _ hp (block_width_succ _ _) hl (headIn_lt u (IPRA.mul_succ _ _))).eqTrans
    ((horizontal_eq _ _ _ e ?_).eqTrans (blockKrylov_succ _ _ _ _ _).eqSymm)
  exact (mul_assoc _ _ _ _ _ _ _ u).eqTrans (mul_eq _ _ _ _ (.eqRefl _) (blockKrylov_prefix _ _ hp hb))

theorem blockKrylov_stable (hp : Γ ⊢[PRAAx] le two p) (hb : Γ ⊢[PRAAx] le b N)
    (f : Γ ⊢[PRAAx] frameTest p N (b*succ i) (blockKrylov p N b A (succ i)) ≐ one)
    (hl : Γ ⊢[PRAAx] lt L (size p (b*succ i) b))
    (e : Γ ⊢[PRAAx] mul p N (b*succ i) b (mul p N N (b*succ i) A (blockKrylov p N b A (succ i))) L ≐
      headIn p b (monus N b)) :
    let k := b*succ i
    let P := blockKrylov p N b A (succ i)
    Γ ⊢[PRAAx] mul p N k k P (frameInverse p k k (previousBlocks p b i L)) ≐ mul p N N k A P := by
  have u := le_trans Common.one_le_two hp
  exact recover_factor hp (mul_lt _ _ _ _ _ u)
    (horizontal_lt (block_width_succ _ _) hl (headIn_lt u (IPRA.mul_succ _ _))) f (previousBlocks_mul hp hb hl e)

#print axioms previousBlocks_mul
#print axioms blockKrylov_stable

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
