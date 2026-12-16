import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticePreimage

/-! # Pulling a scaled image condition back through a lattice inclusion

The equation X S = A Y replaces the obstruction in the quotient by A
with integral coordinates K Y in the original image. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalLatticePreimage

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalDivision (rationalEq_refl)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalLocalInversion (scaleMat scaleMat_congr_matEq scaleMat_mul_right)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A X K G B M W P q p m t a : PTm n}

theorem image (ia : Γ ⊢[PRAAx] integerMatrix A q)
    (na : Γ ⊢[PRAAx] nonzero (determinant A q))
    (ix : Γ ⊢[PRAAx] integerRect X q p) (ik : Γ ⊢[PRAAx] integerRect K m q)
    (eq : Γ ⊢[PRAAx] matEq (matMul G B t a p) (scaleMat (natCode M) (matMul W X t q p) t p) t p)
    (back : Γ ⊢[PRAAx] matEq (matMul W A t q q) (matMul P K t m q) t q) :
    let S := basis A X q p
    let Y := quotient A X q p
    Γ ⊢[PRAAx] integerRect (matMul K Y m q p) m p ⋏
      matEq (matMul G (matMul B S a p p) t a p)
        (scaleMat (natCode M) (matMul P (matMul K Y m q p) t m p) t p) t p := by
  intro S Y
  have sol := (spec ix ia na).andE₂.andE₂
  have lift := matEq_trans (matMul_assoc W X S t q p p)
    (matEq_trans (matMul_congr_right W t q p sol.andE₂.andE₁)
      (matEq_symm (matMul_assoc W A Y t q q p)))
  have target := matEq_trans (matMul_congr_left Y t q p back) (matMul_assoc P K Y t m q p)
  refine .andI (integer_mul ik sol.andE₁) ?_
  exact matEq_trans (matEq_symm (matMul_assoc G B S t a p p))
    (matEq_trans (matMul_congr_left S t p p eq)
      (matEq_trans (scaleMat_mul_right _ _ S t p p)
        (scaleMat_congr_matEq (rationalEq_refl _) (matEq_trans lift target))))

#print axioms image

end LeanProofs.IPRA.Analysis.RationalLatticePreimage
