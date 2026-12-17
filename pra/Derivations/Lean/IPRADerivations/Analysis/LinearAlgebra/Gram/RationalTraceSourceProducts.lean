import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSourceColumns
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSourceProjection

/-! # Compute the product determinant matrix before changing basis

Use the original inverse on the fixed columns. Select the first
hyperbolic block and subtract the cleared last coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockMatrices (vcatMat)
open RationalBlockPartitions (upper lower)
open RationalBlockTriangular (matNeg matNeg_congr_matEq matEq_vcatMat)
open RationalLocalInversion (scaleMat_mul_right)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {N g t h d X Y : PTm n}

def sourceProducts (X N g t h d : PTm n) :=
  let p := g*h
  let r := t*h
  let Y := sourceColumns X p h r d
  let U := matMul (upper r r) (lower (p+h) (r+r)) r (r+r) (p+h+(r+r))
  let V := negativeProjection N (monus g one*h) p h r
  vcatMat (matMul U Y r d (r+h)) (matNeg (matMul V Y h d (r+h)) h (r+h)) r h (r+h)

theorem source_products (P : PTm n) (pos : Γ ⊢[PRAAx] le one g)
    (dim : Γ ⊢[PRAAx] d ≐ g*h+h+(t*h+t*h)) (hn : Γ ⊢[PRAAx] le one N)
    (eq : Γ ⊢[PRAAx] matEq Y (sourceColumns X (g*h) h (t*h) d) d (t*h+h)) :
    let x := coordinates P N g t h
    Γ ⊢[PRAAx] matEq (x.products Y N h (t*h) d) (sourceProducts X N g t h d) (t*h+h) (t*h+h) := by
  intro x
  have bot := matEq_trans (matEq_symm (scaleMat_mul_right (natCode N) x.negPart Y h d (t*h+h)))
    (matEq_trans (matMul_congr_right _ _ _ _ eq)
      (matMul_congr_left _ _ _ _ (scaled_projection P pos dim hn)))
  exact matEq_vcatMat (matMul_congr_right x.constraint _ _ _ eq) (matNeg_congr_matEq bot)

#print axioms source_products

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
