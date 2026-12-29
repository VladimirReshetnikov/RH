import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClearedPatch
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClearedPrecision
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProducts

/-! # A finite intertwining test for a rational lattice change

If X A and A Y agree to depth 2a+k, applying the same fractional
shear coefficient to X and Y costs a digits. Multiplication by
the inverse shear on the right costs at most another a. Only Y
needs to have square zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (zeroMat)
open RationalColumnDenominator (patchFactor)
open RationalIndependentColumns (complement)
open RationalIntegralBlocks (integral_of_integer)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat)
open RationalMatrixValuation
open RationalRadicalConjugacy (shear)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a k m r X Y A : PTm n}

theorem shear_intertwining_at (ℓ : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] modAt p (a+k) (matMul X A m m r) (matMul A Y m r r) m r) :
    let M := undoPower p a (scaleMat (natCode ℓ) X m m) m
    let N := undoPower p a (scaleMat (natCode ℓ) Y r r) r
    Γ ⊢[PRAAx] modAt p k (matMul (shear M m) A m m r) (matMul A (shear N r) m r r) m r := by
  dsimp only [undoPower,shear]
  refine of_equal hp ?_ (divide_power_bound hp (scaleAt ℓ hp h))
  ipra_mat_expr

theorem patch_intertwining_at (t D : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (sq : Γ ⊢[PRAAx] matEq (matMul Y Y r r r) (zeroMat r r) r r)
    (h : Γ ⊢[PRAAx] modAt p (a+(a+k)) (matMul X A m m r) (matMul A Y m r r) m r) :
    let ℓ := patchFactor p (a+t) D Y r r
    let M := undoPower p a (scaleMat (natCode ℓ) X m m) m
    let N := patchMove p a t D Y r
    Γ ⊢[PRAAx] modAt p k (matMul (matMul (shear M m) A m m r) (complement N r) m r r) A m r := by
  let ℓ := patchFactor p (a+t) D Y r r
  have v := integral_of_integer hp (cleared_patch_integer a t D Y r hp).andE₁
  have inv := (square_zero_patch_inverse p a ℓ sq).andE₂
  exact congrAt hp (rightAt_cleared hp (shear_intertwining_at ℓ hp h) v)
    (matEq_refl _ _ _) (matMul_inverse_pair_right A m inv)

#print axioms shear_intertwining_at
#print axioms patch_intertwining_at

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
