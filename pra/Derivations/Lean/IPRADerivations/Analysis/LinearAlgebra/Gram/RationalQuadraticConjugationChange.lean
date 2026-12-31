import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticBasisChange
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticScalarGrid
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKroneckerTransport
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOuterTransport

/-! # Transporting conjugation through a change of the outer basis

The involution in the new basis factors as the transformed scalar
matrix followed by conjugation of each quadratic coefficient. The
same change of basis carries conjugated blocks to conjugated blocks. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.Analysis.RationalQuadratic

open_ipra
open RationalKroneckerProduct (matKron matMul_matKron matKron_congr_matEq
  outer_identity outer_transfer separate_factors)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m J L S U C D A W : PTm n}

theorem outer_conjugation
    (left : Γ ⊢[PRAAx] matEq (matMul L J m m m) (identityMat m) m m)
    (tr : Γ ⊢[PRAAx] matEq (matMul J S m m m) (matMul U J m m m) m m)
    (shape : Γ ⊢[PRAAx] matEq C (matKron U conjugation m m two two) (m*two) (m*two)) :
    Γ ⊢[PRAAx] matEq (outerChange L C J m) (matKron S conjugation m m two two) (m*two) (m*two) :=
  outer_transfer tr shape (outer_identity two left)

/-- Apply the quadratic conjugation independently before the scalar action. -/
theorem conjugation_factors
    (h : Γ ⊢[PRAAx] matEq D (matKron S conjugation m m two two) (m*two) (m*two)) :
    let k := m*two
    Γ ⊢[PRAAx] matEq D (matMul (matKron S (identityMat two) m m two two)
      (blockMetric conjugation m two) k k k) k k :=
  matEq_trans h (matEq_symm (separate_factors S conjugation m m two))

/-- Removing the coefficient conjugation recovers a quadratic-linear grid. -/
theorem conjugation_grid {P : QBody} {a b : ZT n} {x : PTm n}
    (h : Γ ⊢[PRAAx] matEq D (matKron S conjugation m m two two) (m*two) (m*two))
    (g : Γ ⊢[PRAAx] actionGrid P a b (matKron S (identityMat two) m m two two) x m m) :
    let k := m*two
    Γ ⊢[PRAAx] actionGrid P a b (matMul D (blockMetric conjugation m two) k k k) x m m := by
  intro k
  apply action_grid_congr g
  apply matEq_symm
  exact ipra_chain matEq_trans [
    matMul_congr_left (blockMetric conjugation m two) k k k h,
    matMul_matKron S conjugation (identityMat m) conjugation m m m two two two,
    matKron_congr_matEq (matMul_id_right S m m) involution]

/-- In particular this applies to the transposed pair of blocks supplied
by `RationalIntegralBlocks.adjoint_conjugate`. -/
theorem outer_conjugate_block
    (right : Γ ⊢[PRAAx] matEq (matMul J L m m m) (identityMat m) m m)
    (star : Γ ⊢[PRAAx] matEq (outerChange L C J m) D (m*two) (m*two))
    (pair : Γ ⊢[PRAAx] matEq W
      (matMul C (matMul A C (m*two) (m*two) (m*two)) (m*two) (m*two) (m*two)) (m*two) (m*two)) :
    let k := m*two
    Γ ⊢[PRAAx] matEq (outerChange L W J m)
      (matMul D (matMul (outerChange L A J m) D k k k) k k k) k k := by
  intro k
  refine matEq_trans ?_ (matEq_matMul star (matMul_congr_right (outerChange L A J m) k k k star))
  unfold outerChange
  ipra_mat_mul [pair,outer_identity two right]

#print axioms outer_conjugation
#print axioms conjugation_factors
#print axioms conjugation_grid
#print axioms outer_conjugate_block

end LeanProofs.IPRA.Analysis.RationalQuadratic
