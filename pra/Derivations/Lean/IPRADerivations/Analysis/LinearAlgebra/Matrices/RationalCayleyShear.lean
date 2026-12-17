import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCayleyAdjoint
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNaturalScaling

/-! # Extending a shear to an isometry

The Cayley transform built from M/2 acts as I + M on the orthogonal
complement of the image of M. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalCayley

open_ipra
open GaussianRationalRowIndependence (transpose)
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockTriangular (matAdd matAdd_assoc matAdd_congr_matEq zeroMat matMul_zero_right)
open RationalDivision (reciprocal rationalEq_refl)
open RationalLocalExceptional (scaleMat_add)
open RationalLocalInversion (scaleMat scaleMat_mul_left scaleMat_mul_right scaleMat_eq_mul_left
  scaleMat_congr_matEq scaleMat_one)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram metricAdjoint transpose_scaleMat)
open RationalNaturalScaling (divide_scale scale_succ)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G M X m k : PTm n}

def half (M m : PTm n) := scaleMat (reciprocal (natCode two)) M m m

def shear (G M m : PTm n) :=
  transform (half M m) (metricAdjoint G (half M m) m) m

theorem half_twice (M X m k : PTm n) :
    let Y := matMul (half M m) X m m k
    Γ ⊢[PRAAx] matEq (matAdd Y Y m k) (matMul M X m m k) m k := by
  intro Y
  let Z := matMul M X m m k
  let s : PTm n := reciprocal (natCode two)
  have e := scaleMat_mul_right (Γ := Γ) s M X m m k
  have dbl := matEq_trans (matAdd_congr_matEq (matEq_symm (scaleMat_one (Γ := Γ) Z m k))
    (matEq_refl Z m k)) (scale_succ one Z m k)
  exact matEq_trans (matAdd_congr_matEq e e) (matEq_trans (matEq_symm (scaleMat_add s Z Z m k))
    (matEq_trans (scaleMat_congr_matEq (rationalEq_refl s) dbl)
      (divide_scale two Z m k Common.one_le_two)))

private theorem scaled_null (s : PTm n) (z : Γ ⊢[PRAAx] matEq X (zeroMat m k) m k) :
    Γ ⊢[PRAAx] matEq (scaleMat s X m k) (zeroMat m k) m k :=
  matEq_trans (scaleMat_congr_matEq (rationalEq_refl s) z)
    (matEq_trans (scaleMat_eq_mul_left _ _ _ _) (matMul_zero_right _ _ _ _))

private theorem half_null {A : PTm n}
    (z : Γ ⊢[PRAAx] matEq (matMul A M m m m) (zeroMat m m) m m) :
    Γ ⊢[PRAAx] matEq (matMul A (half M m) m m m) (zeroMat m m) m m :=
  matEq_trans (scaleMat_mul_left _ _ _ _ _ _) (scaled_null _ z)

theorem half_square_zero (mm : Γ ⊢[PRAAx] matEq (matMul M M m m m) (zeroMat m m) m m) :
    Γ ⊢[PRAAx] matEq (matMul (half M m) (half M m) m m m) (zeroMat m m) m m :=
  half_null (matEq_trans (scaleMat_mul_right _ _ _ _ _ _) (scaled_null _ mm))

theorem half_perp
    (perp : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose M m m) G m m m) X m m k)
      (zeroMat m k) m k) :
    Γ ⊢[PRAAx] matEq (matMul (matMul (transpose (half M m) m m) G m m m) X m m k)
      (zeroMat m k) m k := by
  let s : PTm n := reciprocal (natCode two)
  have step := matEq_trans (matMul_congr_left G m m m (transpose_scaleMat (Γ := Γ) s M m m))
    (scaleMat_mul_right _ _ _ _ _ _)
  exact matEq_trans (matMul_congr_left X m m k step)
    (matEq_trans (scaleMat_mul_right _ _ _ _ _ _) (scaled_null s perp))

theorem shear_isometry (sym : Γ ⊢[PRAAx] symmetric G m)
    (nz : Γ ⊢[PRAAx] nonzero (determinant G m))
    (mm : Γ ⊢[PRAAx] matEq (matMul M M m m m) (zeroMat m m) m m)
    (iso : Γ ⊢[PRAAx] matEq (metricGram G M m m) (zeroMat m m) m m) :
    Γ ⊢[PRAAx] matEq (metricGram G (shear G M m) m m) G m m :=
  adjoint_isometry sym nz (half_square_zero mm) (half_null (half_perp iso))

theorem shear_apply (mm : Γ ⊢[PRAAx] matEq (matMul M M m m m) (zeroMat m m) m m)
    (iso : Γ ⊢[PRAAx] matEq (metricGram G M m m) (zeroMat m m) m m)
    (perp : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose M m m) G m m m) X m m k)
      (zeroMat m k) m k) :
    Γ ⊢[PRAAx] matEq (matMul (shear G M m) X m m k) (matAdd X (matMul M X m m k) m k) m k :=
  matEq_trans (transform_apply (half_square_zero mm)
    (adjoint_zero_of_perp (half_null (half_perp iso))) (adjoint_zero_of_perp (half_perp perp)))
    (matEq_trans (matAdd_assoc _ _ _ _ _) (matAdd_congr_matEq (matEq_refl X m k) (half_twice M X m k)))

#print axioms half_twice
#print axioms half_square_zero
#print axioms half_perp
#print axioms shear_isometry
#print axioms shear_apply

end LeanProofs.IPRA.Analysis.RationalCayley
