import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphModel
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLastMotion
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalUnstackImage

/-! # Free columns of an invertible coordinate chart

Lift the first two summands through the inverse chart. Their coordinate
rows form the identity, while both the constraint and dual rows vanish. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open RationalBlockMatrices (hcatMat vcatMat)
open RationalBlockPartitions (upper top)
open RationalBlockRank (unstack_zero unstack_image)
open RationalBlockTriangular (zeroMat matMul_vcat_left)
open RationalMatrixAlgebra
open RationalMetricPairing (inverse_image)
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p h d r : PTm n}

def free (x : Coordinates n) (p h d r : PTm n) :=
  matMul (ratInv (x.chart p h d r) d)
    (vcatMat (identityMat (p+h)) (zeroMat (r+r) (p+h)) (p+h) (r+r) (p+h)) d d (p+h)

theorem free_blocks (x : Coordinates n) (dim : Γ ⊢[PRAAx] d ≐ p+h+(r+r))
    (nz : Γ ⊢[PRAAx] nonzero (determinant (x.chart p h d r) d)) :
    let Y := x.free p h d r
    Γ ⊢[PRAAx] matEq (matMul (vcatMat x.pos x.negPart p h d) Y (p+h) d (p+h)) (identityMat (p+h)) (p+h) (p+h) ⋏
      matEq (matMul (vcatMat x.constraint x.dual r r d) Y (r+r) d (p+h)) (zeroMat (r+r) (p+h)) (r+r) (p+h) := by
  intro Y
  let m := p+h
  let k := r+r
  let I := identityMat m
  let Z := zeroMat k m
  have lift := inverse_image (vcatMat I Z m k m) m nz
  have image := matEq_congr (matMul_congr (.eqRefl _) (.eqRefl _) dim (.eqRefl d) (.eqRefl m))
    (.eqRefl _) dim (.eqRefl m) lift
  exact unstack_image image

theorem free_rows (x : Coordinates n) (dim : Γ ⊢[PRAAx] d ≐ p+h+(r+r))
    (nz : Γ ⊢[PRAAx] nonzero (determinant (x.chart p h d r) d)) :
    Γ ⊢[PRAAx] matEq (matMul x.pos (x.free p h d r) p d (p+h))
      (hcatMat (identityMat p) (zeroMat p h) p p h) p (p+h) ⋏
      matEq (matMul x.constraint (x.free p h d r) r d (p+h)) (zeroMat r (p+h)) r (p+h) := by
  have blocks := x.free_blocks dim nz
  have rows := matEq_trans (matEq_symm (matMul_vcat_left x.pos x.negPart (x.free p h d r) p h d (p+h)))
    blocks.andE₁
  exact .andI (matEq_trans (matEq_symm (top _ _ p h (p+h)))
    (matEq_trans (matMul_congr_right _ p (p+h) (p+h) rows) (matMul_id_right (upper p h) p (p+h))))
    (unstack_zero blocks.andE₂).andE₁

#print axioms free_blocks
#print axioms free_rows

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
