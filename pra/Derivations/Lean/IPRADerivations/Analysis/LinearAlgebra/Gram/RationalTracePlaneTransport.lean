import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePlaneSeed
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceIntegralCoordinates

/-! # Pull back the fixed inclusions through a common transport

For a motion A X only the preimage under A of the selected columns
must be integral. A may have denominators on the other columns.
The integral inverse of X then gives both product tests. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalDivision (rationalEq_symm)
open RationalIntegralBlocks (integerRect integer_mul integer_rect_of_matEq)
open RationalLocalInversion (scaleMat)
open RationalLocalSmith (nonzero_multiply_iff)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv ratInv_matMul)
open RationalPrimeValuation (nonzero)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T P N g t u h A X d S Y w : PTm n}

theorem pull_product (nz : Γ ⊢[PRAAx] nonzero (determinant (matMul A X d d d) d))
    (ix : Γ ⊢[PRAAx] integerMatrix (ratInv X d) d)
    (eq : Γ ⊢[PRAAx] matEq Y S d w)
    (cols : Γ ⊢[PRAAx] integerRect (matMul (ratInv A d) S d d w) d w) :
    Γ ⊢[PRAAx] integerRect (matMul (ratInv (matMul A X d d d) d) Y d d w) d w := by
  have factors := (nonzero_multiply_iff _ _).iffMp
    (nonzero_of_rationalEq nz (rationalEq_symm (determinant_matMul A X d)))
  have inv := ratInv_matMul A X d factors.andE₁ factors.andE₂
  refine integer_rect_of_matEq (wellFormedRect_matMul _ _ _ _ _) ?_ (integer_mul ix cols)
  exact matEq_trans (matMul_congr_right _ _ _ _ eq)
    (matEq_trans (matMul_congr_left S d d w inv) (matMul_assoc _ _ S d d d w))

def integralPreimage (A g t u h : PTm n) :=
  let d := u*h
  let r := t*h
  integerRect (matMul (ratInv A d) (inclusions (g*h) h r) d d (r+h)) d (r+h)

theorem transported_products (pos : Γ ⊢[PRAAx] le one g)
    (size : Γ ⊢[PRAAx] u ≐ g+one+(t+t)) (hn : Γ ⊢[PRAAx] le one N)
    (cols : Γ ⊢[PRAAx] integralPreimage A g t u h)
    (ix : Γ ⊢[PRAAx] integerMatrix (ratInv X (u*h)) (u*h)) :
    let d := u*h
    let k := g*h
    let r := t*h
    let F := matMul A X d d d
    let x := coordinates P N g t h
    let y := x.weighted T t h d
    let Z := x.pulled F k h d r
    (Γ ⊢[PRAAx] nonzero (determinant (y.chart k h d r) d)) →
    (Γ ⊢[PRAAx] nonzero (determinant F d)) →
    (Γ ⊢[PRAAx] integerRect (matMul x.constraint Z r d (r+h)) r (r+h) ⋏
      integerRect (scaleMat (natCode N) (matMul x.negPart Z h d (r+h)) h (r+h)) h (r+h)) := by
  intro d k r F x y Z chart nz
  have dim : Γ ⊢[PRAAx] u*h ≐ g*h+h+(t*h+t*h) := by ipra_rw [size]; ipra_ring
  have seed := plane_seed (P := P) (N := N) (T := T) pos dim chart
  exact integral_products P pos size hn (pull_product nz ix seed cols)

#print axioms pull_product
#print axioms transported_products

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
