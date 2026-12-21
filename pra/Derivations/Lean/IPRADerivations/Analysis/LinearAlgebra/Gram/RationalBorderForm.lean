import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderMetric
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockProducts
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceAndProjectors

/-! # The Gram matrix of two lists with a matrix added to the final block -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalBorderMetric

open_ipra
open RationalBlockMatrices (hcatMat blockDiagMat)
open RationalBlockTriangular (matAdd zeroMat)
open RationalMatrixTraceAndProjectors (metricGram)

variable {n : ℕ}

def bordered (J C W P b p q : PTm n) :=
  matAdd (metricGram J (hcatMat W P b p q) b (p+q))
    (blockDiagMat (zeroMat p p) C p q) (p+q) (p+q)

open RationalBlockPartitions (blocks block_rows blocks_add_blocks matEq_blocks matMul_vcat_hcat_blocks)
open RationalBlockTriangular (matAdd_congr_matEq matAdd_zero_right)
open RationalMatrixAlgebra

variable {Γ : List (Fm PTm n)}

/-- In the four pairings of two groups of columns, the border changes only
the bottom right block. No symmetry or invertibility is needed. -/
theorem bordered_blocks (J X Y C π a b : PTm n) :
    Γ ⊢[PRAAx] matEq (bordered J C X Y π a b)
      (blocks (metricGram J X π a) (cross J X Y π a b)
        (cross J Y X π b a) (matAdd (metricGram J Y π b) C b b) a b a b) (a+b) (a+b) := by
  have gram := matEq_trans
    (matMul_congr_left (hcatMat X Y π a b) (a+b) π (a+b) (pair_rows (Γ := Γ) J X Y π a b))
    (matMul_vcat_hcat_blocks (pairRows J X π a) (pairRows J Y π b) X Y a b π a b)
  exact ipra_chain matEq_trans [matAdd_congr_matEq gram (block_rows (zeroMat a a) C a b),
    blocks_add_blocks _ _ _ _ _ _ _ _ a b a b,
    matEq_blocks (matAdd_zero_right _ a a) (matAdd_zero_right _ a b)
      (matAdd_zero_right _ b a) (matEq_refl _ b b)]

#print axioms bordered_blocks

end LeanProofs.IPRA.Analysis.RationalBorderMetric
