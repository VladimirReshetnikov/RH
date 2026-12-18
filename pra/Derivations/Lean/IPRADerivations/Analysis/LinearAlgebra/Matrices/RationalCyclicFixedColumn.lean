import IPRADerivations.Analysis.LinearAlgebra.Cofactors.Vectors.RationalNullColumn
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicIteration

/-! # A fixed column from a deficient difference

The null column of I − U has a unit coordinate and is fixed by U.
The first-column statement is expressed in the embedding used by
multiplication matrices in quotient rings.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open GaussianPolynomialDeterminantTerms (cell)
open RationalArgmin (rationalEq)
open RationalBlockTriangular (matAdd matAdd_at matAdd_congr_matEq)
open RationalColumnComposition (first equal)
open RationalDivision (rationalEq_of_eq rationalEq_refl rationalEq_symm rationalEq_trans
  rationalEq_add_congr rationalEq_recode add_zero_left)
open RationalGaussianEmbedding (embed embed_eq_iff embed_zero embed_congr scalarZero)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matAdd_sub_cancel)
open RationalNullColumn (column deficient subst_column subst_deficient vanishes)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSquareComposition (lift mul lift_product get subst_lift subst_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B m i : PTm n}

theorem fixed_invertible (e : Γ ⊢[PRAAx] matEq (matMul A B m m m) B m m)
    (h : Γ ⊢[PRAAx] nonzero (determinant B m)) :
    Γ ⊢[PRAAx] matEq A (identityMat m) m m := by
  have inv := ratInv_mul_right B m h
  refine matEq_trans (matEq_symm (matMul_id_right A m m)) ?_
  refine matEq_trans (matMul_congr_right A m m m (matEq_symm inv)) ?_
  exact matEq_trans (matEq_symm (matMul_assoc A B (ratInv B m) m m m m))
    (matEq_trans (matMul_congr_left _ _ _ _ e) inv)

private theorem product_cell (A B : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] embed (cell (matMul A B m m m) i zero) ≐
      cell (mul (lift A m) (lift B m) m) i zero := by
  have hm := le_trans (Common.one_le_succ _) hi
  exact (embed_congr (matMul_square_cell A B _ _ _ hi hm)).eqTrans
    ((matrix_lookup _ _ _ _ _ hi hm).eqSymm.eqTrans (get (lift_product A B m) hi hm))

private theorem fixed_at (hi : Γ ⊢[PRAAx] lt i m)
    (h : Γ ⊢[PRAAx] rationalEq (cell (matMul (difference A m) B m m m) i zero) scalarZero) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul A B m m m) i zero) (cell B i zero) := by
  let C := matMul A B m m m
  let D := matMul (difference A m) B m m m
  have hm := le_trans (Common.one_le_succ _) hi
  have e : Γ ⊢[PRAAx] matEq (matAdd D C m m) B m m :=
    matEq_trans (matAdd_congr_matEq (diff_apply A B m m) (matEq_refl C m m))
      (matAdd_sub_cancel B C m m)
  have z := rationalEq_trans (rationalEq_of_eq (matAdd_at D C m m i zero hi hm))
    (rationalEq_add_congr h (rationalEq_refl _))
  have simple := rationalEq_trans z (rationalEq_trans (rationalEq_of_eq (add_zero_left _))
    (rationalEq_recode _))
  exact rationalEq_trans (rationalEq_symm simple) (matEq_at e hi hm)

theorem fixed_column (h : Γ ⊢[PRAAx] deficient (difference A m) m) :
    let C := column (difference A m) m
    Γ ⊢[PRAAx] first (mul (lift A m) (lift C m) m) (lift C m) m := by
  dsimp only [first,equal]
  ipra_enter [hi] with [h] using [subst_deficient,subst_difference,subst_column,subst_lift,subst_mul]
  ipra_scope i sh Δ shifting [A,m]
  let B := difference A' m'
  let C := column B m'
  have eq := (product_cell B C hi).eqTrans ((vanishes B m' i h hi).eqTrans embed_zero.eqSymm)
  have fixed := fixed_at (A := A') (B := C) hi ((embed_eq_iff _ _).iffMp eq)
  exact (product_cell A' C hi).eqSymm.eqTrans (((embed_eq_iff _ _).iffMpr fixed).eqTrans
    (matrix_lookup C m' m' i zero hi (le_trans (Common.one_le_succ _) hi)).eqSymm)

#print axioms fixed_invertible
#print axioms fixed_column

end LeanProofs.IPRA.Analysis.RationalCyclicAction
