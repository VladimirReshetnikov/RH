import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSummandComparison
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSummandMaps

/-! # Both coordinate summands of the comparison metric -/

set_option autoImplicit false
set_option maxHeartbeats 580000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open RationalBlockMatrices (blockDiagMat)
open RationalBlockPartitions (upper lower)
open RationalEqualizerTrace
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem metricSummand_left (G H A B T U r s : PTm n) :
    Γ ⊢[PRAAx] metricSummand (blockDiagMat G H r s) (blockDiagMat A B r s)
      (blockDiagMat T U r s) (inclLeft r s) (upper r s) G A T (r+s) r := by
  have l : Γ ⊢[PRAAx] lifts (blockDiagMat A B r s) (blockDiagMat T U r s)
      (inclLeft r s) (upper r s) A T (r+s) r :=
    ipra_and [upper_inclLeft r s,blockDiag_inclLeft A B r s,blockDiag_inclLeft T U r s]
  exact ipra_and [l,upper_blockDiag A B r s,upper_blockDiag T U r s,
    matEq_trans (blockDiag_inclLeft G H r s)
      (matMul_congr_left G (r+s) r r (matEq_symm (transpose_upper r s)))]

theorem metricSummand_right (G H A B T U r s : PTm n) :
    Γ ⊢[PRAAx] metricSummand (blockDiagMat G H r s) (blockDiagMat A B r s)
      (blockDiagMat T U r s) (inclRight r s) (lower r s) H B U (r+s) s := by
  have l : Γ ⊢[PRAAx] lifts (blockDiagMat A B r s) (blockDiagMat T U r s)
      (inclRight r s) (lower r s) B U (r+s) s :=
    ipra_and [lower_inclRight r s,blockDiag_inclRight A B r s,blockDiag_inclRight T U r s]
  exact ipra_and [l,lower_blockDiag A B r s,lower_blockDiag T U r s,
    matEq_trans (blockDiag_inclRight G H r s)
      (matMul_congr_left H (r+s) s s (matEq_symm (transpose_lower r s)))]

#print axioms metricSummand_left
#print axioms metricSummand_right

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
