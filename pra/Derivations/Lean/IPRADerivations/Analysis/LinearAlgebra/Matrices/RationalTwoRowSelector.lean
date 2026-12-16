import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFieldRowRank
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFieldRowBlocks
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTwoRowBlocks
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockRowVanishing


/-! # Selecting a whole row block in field dimension one

A rational basis R of the image of a two-row field matrix A
has a nonsingular square block. Otherwise both rows of A vanish,
contradicting the left inverse of R in positive dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.RationalBlockRank

open_ipra
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat)
open RationalBlockMatrices (subMat)
open RationalBlockTriangular (zeroMat matMul_zero_left)
open RationalLocalDefect (matEq_subMat matMul_subMat_rows)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a A R L X Y k h i : PTm n}

theorem row_fit (h : PTm n) {w : PTm n} (hi : Γ ⊢[PRAAx] lt i w) :
    Γ ⊢[PRAAx] le (i*h+h) (w*h) :=
  le_congr (by ipra_ring) (.eqRefl _)
    (mul_le_mul_right h (le_congr (succ_eq_add_one i) (.eqRefl _) hi))

def row_det (R i h : PTm n) := nonzero (determinant (subMat R (i*h) zero h h) h)

theorem row_alternative (field : Γ ⊢[PRAAx] isRatField E a h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a two k h A)
    (eq : Γ ⊢[PRAAx] matEq A (matMul R Y (two*h) h (k*h)) (two*h) (k*h))
    (hi : Γ ⊢[PRAAx] lt i two) :
    Γ ⊢[PRAAx] matEq (subMat A (i*h) zero h (k*h)) (zeroMat h (k*h)) h (k*h) ⋎ row_det R i h := by
  have fit := row_fit h hi
  have cols := le_congr (zero_add (k*h)).eqSymm (.eqRefl _) (le_refl (Γ := Γ) (k*h))
  exact row_factor field (row_field ha hi) (matEq_trans (matEq_subMat fit cols eq)
    (matEq_symm (matMul_subMat_rows R Y _ _ _ _ _ fit)))

theorem select_row (field : Γ ⊢[PRAAx] isRatField E a h)
    (hh : Γ ⊢[PRAAx] le one h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a two k h A)
    (eq : Γ ⊢[PRAAx] matEq A (matMul R Y (two*h) h (k*h)) (two*h) (k*h))
    (back : Γ ⊢[PRAAx] matEq (matMul A X (two*h) (k*h) h) R (two*h) h)
    (left : Γ ⊢[PRAAx] matEq (matMul L R h (two*h) h) (identityMat h) h h) :
    Γ ⊢[PRAAx] row_det R zero h ⋎ row_det R one h := by
  have fst := row_alternative field ha eq (Order.lt_succ_of_le (zero_le one))
  have snd := row_alternative field ha eq (Order.lt_succ_of_le (le_refl one))
  ipra_rcases fst as top | hit with [snd,hh,back,left]
  · ipra_rcases snd as bot | hit with [top,hh,back,left]
    · have vanish := matEq_trans (matEq_symm back)
        (matEq_trans (matMul_congr_left X _ _ _ (two_rows_zero top bot)) (matMul_zero_left _ _ _ _))
      exact .botE _ ((Common.ne_of_lt hh).impE (zero_of_zero_inverse left vanish).eqSymm)
    exact .orI₂ hit
  exact .orI₁ hit

#print axioms select_row

end LeanProofs.IPRA.Analysis.RationalBlockRank
