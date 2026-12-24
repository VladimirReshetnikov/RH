import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGaugeMinimum
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalApproximationLimit
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelCoordinates

/-! # A uniform height bound for the next column

Given a minimizing matrix X, a column Y with score at most b times
the minimum has a bounded numerator adj(X) Y. The bound depends only
on the dimension, the multiplication estimate and b. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalGaugeMinimum

open_ipra
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralAdjugate (weight adj)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (vecZero)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalColumnHeight (height Gauge)
open RationalPositiveDefiniteEquivalence (vecZero_congr_matEq vecZero_zeroMat matEq_zeroMat_of_vecZero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d X Y Z V K m : PTm n} {s : PTm n → PTm n} {b : PTm n}

theorem zero_reflect (nz : Γ ⊢[PRAAx] nonzero (determinant X d)) :
    Γ ⊢[PRAAx] vecZero (matMul X Z d d one) d ⟶ vecZero Z d := by
  refine .impI (vecZero_congr_matEq ?_ (vecZero_zeroMat d))
  exact RationalKernelProduct.cancel_left nz.wk (matEq_trans
    (RationalBlockTriangular.matMul_zero_right d d one X)
    (matEq_symm (matEq_zeroMat_of_vecZero Prf.hyp0)))

def stepBound (d K b : PTm n) := pw (succ ((K+one)*one)) d * pw K d * b

ipra_subst stepBound

theorem step_height (hs : Gauge Γ d s) (ix : Γ ⊢[PRAAx] integerMatrix X d)
    (nz : Γ ⊢[PRAAx] nonzero (determinant X d)) (hd : Γ ⊢[PRAAx] le one d)
    (hm : Γ ⊢[PRAAx] le one m) (top : upper Γ s X d K m) (least : lower Γ s d m)
    (iy : Γ ⊢[PRAAx] integerRect Y d one) (hb : Γ ⊢[PRAAx] le one b)
    (hy : Γ ⊢[PRAAx] le (s Y) (b * m)) :
    Γ ⊢[PRAAx] le (height (matMul (adj X d) Y d d one) d) (stepBound d K b) := by
  have cap := determinant_bound hs ix nz hd hm top least
  have hA := le_trans (show Γ ⊢[PRAAx] le one (weight X d) from nz) cap
  refine RationalColumnApproximation.height_limit (K := K) (g := one)
    hs ix iy (image_adjugate Y ix nz) cap hm (le_refl _) hy
    (integer_mul (RationalIntegralAdjugate.integral ix nz) iy) hA hb top ?_
  intro Z iz
  have hz := zero_reflect (Z := Z) nz
  ipra_cases least (integer_mul ix iz) as [zero,high] with [hz]
  · exact .orI₁ (hz.impE zero)
  · exact .orI₂ (le_congr (.eqRefl _) (one_mul _).eqSymm high)

#print axioms zero_reflect
#print axioms step_height

end LeanProofs.IPRA.Analysis.RationalGaugeMinimum
