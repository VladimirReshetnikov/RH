import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalActionScale

/-! Transport an intertwining relation and a local test through scalar
multiplication. The two scalar denominators can cancel against one
another independently of cancellation inside the matrix product. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalActionScale

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral)
open RationalDivision (rationalEq_refl)
open RationalLocalInversion (scaleMat scaleMat_congr_matEq scaleMat_mul_left
  scaleMat_mul_right integralRect_scaleMat)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p s t X A B E L R m k r l : PTm n}

/-- Scaling the two actions by the same scalar preserves every
rectangular intertwiner X. -/
theorem intertwine (s : PTm n)
    (h : Γ ⊢[PRAAx] matEq (matMul A X m m k) (matMul X B m k k) m k) :
    Γ ⊢[PRAAx] matEq (matMul (scaleMat s A m m) X m m k)
      (matMul X (scaleMat s B k k) m k k) m k :=
  matEq_trans (scaleMat_mul_right _ _ _ _ _ _)
    (matEq_trans (scaleMat_congr_matEq (rationalEq_refl s) h)
      (matEq_symm (scaleMat_mul_left _ _ _ _ _ _)))

theorem integral_scaled (hp : Γ ⊢[PRAAx] prime p)
    (hs : Γ ⊢[PRAAx] integral p (multiply t s))
    (h : Γ ⊢[PRAAx] integralRect p (matMul L E r m k) r k) :
    Γ ⊢[PRAAx] integralRect p (matMul (scaleMat t L r m) (scaleMat s E m k) r m k) r k :=
  integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (scale_product t s L E r m k) (integralRect_scaleMat _ _ _ _ _ hp hs h)

theorem integral_readout (hp : Γ ⊢[PRAAx] prime p)
    (hr : Γ ⊢[PRAAx] integralRect p R r m)
    (h : Γ ⊢[PRAAx] integralRect p (matMul L E m k l) m l) :
    Γ ⊢[PRAAx] integralRect p (matMul (matMul R L r m k) E r k l) r l :=
  integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (matMul_assoc _ _ _ _ _ _ _) (integralRect_matMul _ _ _ _ _ _ hp hr h)

#print axioms intertwine
#print axioms integral_scaled
#print axioms integral_readout

end LeanProofs.IPRA.Analysis.RationalActionScale
