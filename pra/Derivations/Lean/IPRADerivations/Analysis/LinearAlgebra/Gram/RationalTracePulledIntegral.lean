import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSourceWidth
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceFrameImages
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePositiveAction

/-! # Integral pulled columns under a rational positive transport

The positive extension fixes the chosen inclusions. Integrality
of the inverse of the original change of basis therefore suffices
at every presentation of the split width. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralBlocks (integerRect integer_rect_of_matEq subst_integerRect
  integer_mul integer_neg integer_hcat)
open RationalKernelProduct (cancel_left)
open RationalKernelTail (integer_submatrix)
open RationalMatrixAlgebra
open RationalMetricPairing (inverse_image)
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {g s h u r p d X Y A N : PTm n}

theorem pulled_eq (dim : Γ ⊢[PRAAx] u ≐ g+one+(s+s))
    (motion : Y = matMul (positiveAction A N g s h) X (u*h) (u*h) (u*h))
    (nx : Γ ⊢[PRAAx] nonzero (determinant X (u*h)))
    (ny : Γ ⊢[PRAAx] nonzero (determinant Y (u*h))) :
    Γ ⊢[PRAAx] matEq (sourceColumns Y (g*h) h (s*h) (u*h))
      (sourceColumns X (g*h) h (s*h) (u*h)) (u*h) (s*h+h) := by
  have total : Γ ⊢[PRAAx] u*h ≐ g*h+h+(s*h+s*h) := by ipra_rw [dim]; ipra_ring
  have eq := inverse_image (inclusions (g*h) h (s*h)) (s*h+h) ny
  have pull := pull_inclusions A (correction A N (monus g one*h) (g*h) h) total nx
  rw [motion] at eq ny ⊢
  exact cancel_left ny (matEq_trans eq (matEq_symm pull))

theorem pulled_integral (dim : Γ ⊢[PRAAx] u ≐ g+one+(s+s))
    (width : Γ ⊢[PRAAx] r ≐ s*h)
    (motion : Y = matMul (positiveAction A N g s h) X (u*h) (u*h) (u*h))
    (nx : Γ ⊢[PRAAx] nonzero (determinant X (u*h)))
    (ny : Γ ⊢[PRAAx] nonzero (determinant Y (u*h)))
    (int : Γ ⊢[PRAAx] integerMatrix (ratInv X (u*h)) (u*h)) :
    Γ ⊢[PRAAx] integerRect (sourceColumns Y (g*h) h r (u*h)) (u*h) (r+h) := by
  ipra_rw [width] using [subst_integerRect,subst_sourceColumns]
  have total : Γ ⊢[PRAAx] u*h ≐ g*h+h+(s*h+s*h) := by ipra_rw [dim]; ipra_ring
  have cols := inclusions_integral (Γ := Γ) (g*h) h (s*h)
  ipra_rw [← total] at cols using [subst_integerRect]
  exact integer_rect_of_matEq (wellFormedRect_matMul _ _ _ _ _)
    (pulled_eq dim motion nx ny) (integer_mul int cols)

theorem pair_of_pulled (dim : Γ ⊢[PRAAx] d ≐ p+h+(r+r))
    (cols : Γ ⊢[PRAAx] integerRect (sourceColumns Y p h r d) d (r+h)) :
    Γ ⊢[PRAAx] integerRect (sourcePair Y p h r d) d (r+r) := by
  have inc : Γ ⊢[PRAAx] integerRect (inclusions p h r) d (r+h) := by
    ipra_rw [dim] using [subst_integerRect]
    exact inclusions_integral _ _ _
  have a := le_congr (zero_add (Γ := Γ) d).eqSymm (.eqRefl _) (le_refl d)
  have b := le_congr (zero_add (Γ := Γ) r).eqSymm (.eqRefl _) (le_add_right r h)
  exact integer_hcat (integer_neg (integer_submatrix a b inc)) (integer_neg (integer_submatrix a b cols))

#print axioms pulled_eq
#print axioms pulled_integral
#print axioms pair_of_pulled

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
