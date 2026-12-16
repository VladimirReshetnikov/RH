import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSectionUpdate
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameAdjust
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameFree

/-! # Solving the target equations by a frame adjustment

Start with columns realizing the positive projection in the
second chart. Its frame preserves that projection and its
constraint. The invertible product fixes the remaining two rows. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open RationalBlockMatrices (vcatMat)
open RationalBlockPartitions (lower block_rows)
open RationalBlockRank (unstack_image)
open RationalBlockTriangular (zeroMat matMul_vcat_left matEq_vcatMat)
open RationalLocalDefect (matEq_identityMat_blockDiag)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {Y N p h d r : PTm n}

def sectionColumns (x z : Coordinates n) (Y p h d r : PTm n) :=
  adjust (z.free p h d r) Y (vcatMat x.constraint x.negPart r h d)
    (vcatMat (zeroMat r (p+h)) (lower p h) r h (p+h)) (r+h) d (p+h)

theorem section_solve (x z : Coordinates n)
    (dim : Γ ⊢[PRAAx] d ≐ p+h+(r+r))
    (nz : Γ ⊢[PRAAx] nonzero (determinant (z.chart p h d r) d))
    (frame : Γ ⊢[PRAAx] z.frame Y p h r d)
    (prod : Γ ⊢[PRAAx] nonzero (determinant (x.products Y N h r d) (r+h))) :
    let b := p+h
    let X := x.sectionColumns z Y p h d r
    Γ ⊢[PRAAx] matEq (matMul (z.exchangeWith x p h d) X b d b) (identityMat b) b b ⋏
      matEq (matMul x.constraint X r d b) (zeroMat r b) r b ⋏
      matEq (matMul z.constraint X r d b) (zeroMat r b) r b := by
  intro b X
  let Z := z.free p h d r
  let P := vcatMat x.constraint x.negPart r h d
  let W := vcatMat (zeroMat r b) (lower p h) r h b
  have start := z.free_rows dim nz
  have kept := matEq_trans (adjust_keep Z P W b frame.andE₁) start.andE₁
  have ker := matEq_trans (adjust_keep Z P W b frame.andE₂.andE₁) start.andE₂
  have update := unstack_image (adjust_solve Z W b (x.adjust_nonzero prod))
  refine .andI (matEq_trans (matMul_vcat_left _ _ X p h d b) ?_) (.andI update.andE₁ ker)
  exact matEq_trans (matEq_vcatMat kept update.andE₂) (matEq_symm
    (matEq_trans (matEq_identityMat_blockDiag p h) (block_rows (identityMat p) (identityMat h) p h)))

#print axioms section_solve

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
