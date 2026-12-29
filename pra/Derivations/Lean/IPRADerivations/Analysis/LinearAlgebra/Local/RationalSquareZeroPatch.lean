import IPRADerivations.Analysis.LinearAlgebra.Local.RationalReadArrows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCayleySquareZero

/-! # Replacing a square-zero numerator without changing a local marking

Multiplying X by a natural number congruent to one modulo p^(a+k)
preserves the fractional shear up to precision k. All quadratic
terms vanish before taking the congruence, so no further digits
are lost. -/

set_option autoImplicit false
set_option maxHeartbeats 1080000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (zeroMat)
open RationalCayley (opposite_inverse)
open RationalIndependentColumns (complement)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scaleMat_one)
open RationalMatrixValuation
open RationalRadicalConjugacy (shear)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a k ℓ X m : PTm n}

theorem square_zero_patch_inverse (p a ℓ : PTm n)
    (sq : Γ ⊢[PRAAx] matEq (matMul X X m m m) (zeroMat m m) m m) :
    let N := undoPower p a (scaleMat (natCode ℓ) X m m) m
    Γ ⊢[PRAAx] matEq (matMul (complement N m) (shear N m) m m m) (identityMat m) m m ⋏
      matEq (matMul (shear N m) (complement N m) m m m) (identityMat m) m m := by
  intro N
  have nn : Γ ⊢[PRAAx] matEq (matMul N N m m m) (zeroMat m m) m m := by
    unfold N undoPower
    ipra_mat_expr [sq]
  have inv := opposite_inverse nn
  refine .andI ?_ inv
  unfold complement shear
  ipra_mat_expr [nn]

theorem square_zero_patch (hp : Γ ⊢[PRAAx] prime p)
    (ix : Γ ⊢[PRAAx] integralRect p X m m)
    (sq : Γ ⊢[PRAAx] matEq (matMul X X m m m) (zeroMat m m) m m)
    (res : Γ ⊢[PRAAx] rem ℓ (pw p (a+k)) ≐ one) :
    let M := undoPower p a X m
    let N := undoPower p a (scaleMat (natCode ℓ) X m m) m
    Γ ⊢[PRAAx] matEq (matMul (complement N m) (shear N m) m m m) (identityMat m) m m ⋏
      matEq (matMul (shear N m) (complement N m) m m m) (identityMat m) m m ⋏
      modAt p k (matMul (shear M m) (complement N m) m m m) (identityMat m) m m ⋏
      modAt p k (matMul (shear N m) (complement M m) m m m) (identityMat m) m m := by
  intro M N
  have inv := square_zero_patch_inverse p a ℓ sq
  have near := transAt hp (reduceAt ℓ (a+k) hp ix)
    (eqAt hp (matEq_trans (nat_scale_congr X m m res) (scaleMat_one _ _ _)))
  refine ipra_and [inv.andE₁,inv.andE₂,of_equal hp ?_ (divide_power_bound hp (symmAt hp near)),
    of_equal hp ?_ (divide_power_bound hp near)]
  all_goals
    unfold M N undoPower shear complement
    ipra_mat_expr [sq]

#print axioms square_zero_patch_inverse
#print axioms square_zero_patch

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
