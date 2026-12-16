import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameColumns
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameFree

/-! # A frame from the inverse coordinate chart

The first r columns select the dual rows and the final h columns
select the negative summand. Both selections kill the positive
and constraint rows. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open RationalBlockMatrices (vcatMat)
open RationalBlockPartitions (upper)
open RationalBlockRank (unstack_image)
open RationalBlockTriangular (zeroMat)
open RationalMatrixAlgebra
open RationalMetricPairing (inverse_image)
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p h d r : PTm n}

def seed (x : Coordinates n) (p h d r : PTm n) :=
  matMul (ratInv (x.chart p h d r) d)
    (vcatMat (vcatMat (zeroMat p (r+h)) (reader r h) p h (r+h))
      (vcatMat (zeroMat r (r+h)) (upper r h) r r (r+h)) (p+h) (r+r) (r+h)) d d (r+h)

theorem seed_rows (x : Coordinates n) (dim : Γ ⊢[PRAAx] d ≐ p+h+(r+r))
    (nz : Γ ⊢[PRAAx] nonzero (determinant (x.chart p h d r) d)) :
    let Y := x.seed p h d r
    Γ ⊢[PRAAx] x.frame Y p h r d ⋏ matEq (matMul x.dual Y r d (r+h)) (upper r h) r (r+h) := by
  let A := vcatMat (zeroMat p (r+h)) (reader r h) p h (r+h)
  let B := vcatMat (zeroMat r (r+h)) (upper r h) r r (r+h)
  have lift := inverse_image (vcatMat A B (p+h) (r+r) (r+h)) (r+h) nz
  have rows := unstack_image (matEq_congr (matMul_congr (.eqRefl _) (.eqRefl _) dim
    (.eqRefl d) (.eqRefl (r+h))) (.eqRefl _) dim (.eqRefl _) lift)
  have coords := unstack_image rows.andE₁
  have constraints := unstack_image rows.andE₂
  exact .andI (.andI coords.andE₁ (.andI constraints.andE₁
    (matEq_trans coords.andE₂ (last_reader r h)))) constraints.andE₂

theorem seed_frame (x : Coordinates n) (dim : Γ ⊢[PRAAx] d ≐ p+h+(r+r))
    (nz : Γ ⊢[PRAAx] nonzero (determinant (x.chart p h d r) d)) :
    Γ ⊢[PRAAx] x.frame (x.seed p h d r) p h r d :=
  (x.seed_rows dim nz).andE₁

#print axioms seed_rows
#print axioms seed_frame

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
