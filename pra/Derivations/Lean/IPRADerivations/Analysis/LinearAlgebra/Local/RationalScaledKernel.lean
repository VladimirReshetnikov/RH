import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDualClearing
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixDenominator

/-! # Integral solutions to A X = M Y with rational A

Clear denominators by d and solve the integral congruence for d A
at modulus d M. Both equations have the same quotient Y, so the
integral retraction reads coordinates directly from the original pair. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalScaledKernel

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_multiply)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalDivision (rationalEq_of_eq rationalEq_refl)
open RationalIntegralBlocks (integerRect)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_congr_matEq scaleMat_mul_right
  scaleMat_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixDenominator (clear subst_clear)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A X Y q p k M : PTm n}

def cleared (A q p : PTm n) := scaleMat (natCode (clear A q p)) A q p

def basis (A q p M : PTm n) :=
  RationalLevelBasis.basis (cleared A q p) p q (clear A q p * M)

def quotient (A q p M : PTm n) :=
  RationalLevelBasis.quotient (cleared A q p) p q (clear A q p * M)

def coordinates (A X Y q p k M : PTm n) :=
  RationalKernelProduct.read (RationalLevelBasis.left (cleared A q p) p q (clear A q p * M)) X Y p q k

ipra_subst cleared [subst_scaleMat,subst_natCode,subst_clear]
ipra_subst basis [RationalLevelBasis.subst_basis,subst_cleared,subst_clear]
ipra_subst quotient [RationalLevelBasis.subst_quotient,subst_cleared,subst_clear]
ipra_subst coordinates [RationalKernelProduct.subst_read,RationalLevelBasis.subst_left,
  subst_cleared,subst_clear]

theorem scale_product (d M Y q k : PTm n) :
    Γ ⊢[PRAAx] matEq (scaleMat (natCode d) (scaleMat (natCode M) Y q k) q k)
      (scaleMat (natCode (d*M)) Y q k) q k :=
  matEq_trans (scaleMat_scaleMat _ _ Y q k)
    (scaleMat_congr_matEq (rationalEq_of_eq (natCode_multiply d M)) (matEq_refl Y q k))

theorem spec (A q p : PTm n) (hm : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] integerMatrix (basis A q p M) p ⋏
      nonzero (determinant (basis A q p M) p) ⋏ integerRect (quotient A q p M) q p ⋏
      matEq (matMul A (basis A q p M) q p p)
        (scaleMat (natCode M) (quotient A q p M) q p) q p := by
  have hd := RationalMatrixDenominator.positive (Γ := Γ) A q p
  have pos := Common.one_le_mul _ _ hd hm
  have h := RationalLevelBasis.spec (RationalMatrixDenominator.integer A q p) pos (le_refl q)
  have nz := (RationalKernelProduct.regular pos h.andE₁).andE₂
  refine .andI h.andE₁.andE₂.andE₁ (.andI nz (.andI h.andE₂ (RationalLevelBasis.cancel_scale hd ?_)))
  exact matEq_trans (matEq_symm (scaleMat_mul_right _ A _ q p p))
    (matEq_trans h.andE₁.andE₂.andE₂.andE₂.andE₂.andE₁ (matEq_symm (scale_product _ M _ q p)))

theorem recover (hm : Γ ⊢[PRAAx] le one M)
    (ix : Γ ⊢[PRAAx] integerRect X p k) (iy : Γ ⊢[PRAAx] integerRect Y q k)
    (eq : Γ ⊢[PRAAx] matEq (matMul A X q p k) (scaleMat (natCode M) Y q k) q k) :
    Γ ⊢[PRAAx] integerRect (coordinates A X Y q p k M) p k ⋏
      matEq (matMul (basis A q p M) (coordinates A X Y q p k M) p p k) X p k := by
  have pos := Common.one_le_mul _ _ (RationalMatrixDenominator.positive A q p) hm
  have h := RationalLevelBasis.spec (RationalMatrixDenominator.integer A q p) pos (le_refl q)
  refine RationalKernelProduct.recover pos h.andE₁ ix iy ?_
  exact matEq_trans (scaleMat_mul_right _ A X q p k)
    (matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) eq) (scale_product _ M Y q k))

#print axioms spec
#print axioms recover

end LeanProofs.IPRA.Analysis.RationalScaledKernel
