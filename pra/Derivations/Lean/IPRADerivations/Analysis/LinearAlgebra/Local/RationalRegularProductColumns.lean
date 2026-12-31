import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralUnitColumns

/-! # Local integrality of a product from the images of the units

For rectangular regular operators T and A, it suffices to check the
columns T (A eⱼₕ). The product already has normalized rational entries. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalBlockAlgebraDeterminant (isBlockAlgMat isBlockAlgMat_matMul)
open RationalIntegralBlocks (integerBasis)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (stdCol subst_stdCol isRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a p T A u v w h j : PTm n}

def integralUnitImages (p T A u v w h : PTm n) :=
  let s := fun r : PTm n => Syn.shift r
  let m := s u * s h
  let k := s v * s h
  let r := s w * s h
  Fm.all (lt (var 0) (s w) ⟶ integralRect (s p)
    (matMul (s T) (matMul (s A) (stdCol r (var 0*s h)) k r one) m k one) m one)

ipra_subst integralUnitImages [subst_integralRect,subst_matMul,subst_stdCol]

theorem integralUnitImages_at (cols : Γ ⊢[PRAAx] integralUnitImages p T A u v w h)
    (hj : Γ ⊢[PRAAx] lt j w) :
    Γ ⊢[PRAAx] integralRect p
      (matMul T (matMul A (stdCol (w*h) (j*h)) (v*h) (w*h) one) (u*h) (v*h) one) (u*h) one := by
  ipra_elim cols at j with [hj] using [integralUnitImages,subst_integralRect,subst_matMul,subst_stdCol]

theorem integral_product_of_unit_images (hp : Γ ⊢[PRAAx] prime p)
    (alg : Γ ⊢[PRAAx] isRatAlg E a h) (basis : Γ ⊢[PRAAx] integerBasis E h)
    (hh : Γ ⊢[PRAAx] le one h) (unit : Γ ⊢[PRAAx] matEq a (stdCol h zero) h one)
    (t : Γ ⊢[PRAAx] isBlockAlgMat E a u v h T) (r : Γ ⊢[PRAAx] isBlockAlgMat E a v w h A)
    (cols : Γ ⊢[PRAAx] integralUnitImages p T A u v w h) :
    Γ ⊢[PRAAx] integralRect p (matMul T A (u*h) (v*h) (w*h)) (u*h) (w*h) := by
  refine integral_of_unit_columns hp basis hh unit (isBlockAlgMat_matMul alg t r)
    (wellFormedRect_matMul _ _ _ _ _) ?_
  unfold integralUnitColumns
  ipra_enter [hj] with [hp,cols] using [subst_prime,subst_integralUnitImages,subst_integralRect,
    subst_matMul,subst_stdCol]
  exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (matMul_assoc _ _ _ _ _ _ _) (integralUnitImages_at cols hj)

#print axioms subst_integralUnitImages
#print axioms integralUnitImages_at
#print axioms integral_product_of_unit_images

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
