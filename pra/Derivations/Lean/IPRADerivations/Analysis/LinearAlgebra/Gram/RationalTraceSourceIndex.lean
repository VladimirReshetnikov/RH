import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameIndexCongruence
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePulledIntegral

/-! # The original frame index after positive transport

The second list of columns is pulled back along a rational motion.
Its entries agree with those from the integral change of basis,
so even when the two lists intersect we recover the original index. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open RationalBlockTriangular (matNeg_congr_matEq matEq_hcatMat)
open RationalCommonIndex (frameIndex subst_frameIndex)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalFrameIndex (index_congr_matEq)
open RationalLocalLattice (matEq_subMat_zero)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {g s h u r X Y A N : PTm n}

theorem source_index_width (X p d h : PTm n) {a : PTm n} (width : Γ ⊢[PRAAx] r ≐ a) :
    Γ ⊢[PRAAx] frameIndex (sourcePair X p h r d) d (r+r) ≐
      frameIndex (sourcePair X p h a d) d (a+a) := by
  ipra_rw [width] using [subst_frameIndex,subst_sourcePair]

theorem source_index (dim : Γ ⊢[PRAAx] u ≐ g+one+(s+s))
    (width : Γ ⊢[PRAAx] r ≐ s*h)
    (motion : Y = matMul (positiveAction A N g s h) X (u*h) (u*h) (u*h))
    (nx : Γ ⊢[PRAAx] nonzero (determinant X (u*h)))
    (ny : Γ ⊢[PRAAx] nonzero (determinant Y (u*h)))
    (int : Γ ⊢[PRAAx] integerMatrix (ratInv X (u*h)) (u*h)) :
    let d := u*h
    let p := g*h
    Γ ⊢[PRAAx] frameIndex (sourcePair Y p h r d) d (r+r) ≐
      frameIndex (sourcePair X p h (s*h) d) d (s*h+s*h) := by
  intro d p
  have total : Γ ⊢[PRAAx] u*h ≐ g*h+h+(s*h+s*h) := by ipra_rw [dim]; ipra_ring
  have iy := pair_of_pulled total (pulled_integral dim (.eqRefl _) motion nx ny int)
  have ix := (source_integral total int).andE₂
  have cols := matEq_subMat_zero (le_refl d) (le_add_right (s*h) h) (pulled_eq dim motion nx ny)
  have pair : Γ ⊢[PRAAx] matEq (sourcePair Y p h (s*h) d) (sourcePair X p h (s*h) d) d (s*h+s*h) :=
    matEq_hcatMat (matEq_refl _ _ _) (matNeg_congr_matEq cols)
  exact (source_index_width Y p d h width).eqTrans (index_congr_matEq iy ix pair).andE₂

#print axioms source_index_width
#print axioms source_index

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
