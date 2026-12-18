import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicCommutation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnComposition
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalElementaryMatrices

/-! # Recovering entries from a cyclic vector

If C maps the first unit vector to the j-th one, every endomorphism
commuting with C has j-th column C applied to its first column.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open GaussianPolynomialDeterminantTerms (cell)
open RationalArgmin (rationalEq)
open RationalColumnComposition (first compose_at)
open RationalElementaryMatrices (swapMat matMul_swap_right swapIdx_r)
open RationalGaussianEmbedding (embed embed_eq_iff embed_congr)
open RationalMatrixAlgebra
open RationalSquareComposition (lift mul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B C i j m : PTm n}

theorem at_generator (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (act : Γ ⊢[PRAAx] first (lift C m) (lift (swapMat m zero j) m) m)
    (h : Γ ⊢[PRAAx] commutes C A m) :
    Γ ⊢[PRAAx] cell (mul (lift C m) (lift A m) m) i zero ≐ embed (cell A i j) := by
  have hm : Γ ⊢[PRAAx] lt zero m := le_trans (Common.one_le_succ i) hi
  refine (matMul_cell_rightMap C A m m m i zero hi hm).eqSymm.eqTrans ?_
  refine ((embed_eq_iff _ _).iffMpr (matEq_at h hi hm)).eqTrans ?_
  refine (matMul_cell_rightMap A C m m m i zero hi hm).eqTrans ?_
  refine (compose_at (lift A m) act hi hm hm).eqTrans ?_
  refine (matMul_cell_rightMap A (swapMat m zero j) m m m i zero hi hm).eqSymm.eqTrans ?_
  exact ((embed_eq_iff _ _).iffMpr (matMul_swap_right A m m zero j i zero hm hj hi hm)).eqTrans
    (embed_congr (cell_congr (.eqRefl _) (.eqRefl _) (swapIdx_r zero j zero (.eqRefl _))))

theorem equal_at_generator (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (act : Γ ⊢[PRAAx] first (lift C m) (lift (swapMat m zero j) m) m)
    (a : Γ ⊢[PRAAx] commutes C A m) (b : Γ ⊢[PRAAx] commutes C B m)
    (same : Γ ⊢[PRAAx] first (lift A m) (lift B m) m) :
    Γ ⊢[PRAAx] rationalEq (cell A i j) (cell B i j) := by
  have hm : Γ ⊢[PRAAx] lt zero m := le_trans (Common.one_le_succ i) hi
  exact (embed_eq_iff _ _).iffMp ((at_generator hi hj act a).eqSymm.eqTrans
    ((compose_at (lift C m) same hi hm hm).eqTrans (at_generator hi hj act b)))

#print axioms equal_at_generator

end LeanProofs.IPRA.Analysis.RationalCyclicAction
