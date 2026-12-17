import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalStabilizedRows
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalBorderedColumns
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockPartitions

/-! # Reading the first columns from a nonsingular bordered Gram matrix

The added form vanishes on the first coordinate block. This produces a
rational left inverse of the original columns even for a singular metric. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalBorderMetric

open_ipra
open RationalBlockMatrices (hcatMat blockDiagMat)
open RationalBlockPartitions (upper top)
open RationalBlockTriangular (zeroMat matEq_vcatMat matMul_blockDiag_vcat matMul_hcat_vcat
  matAdd_zero_right matAdd_congr_matEq matMul_zero_right)
open RationalBorderedColumns (initial)
open RationalBorderPairing (vcat_zero)
open RationalLocalExceptional (matMul_add_left)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {J C W P b p q : PTm n}

theorem border_columns (J C W P b p q : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (bordered J C W P b p q) (initial p q) (p+q) (p+q) p)
      (cross J (hcatMat W P b p q) W b (p+q) p) (p+q) p := by
  have cols := matEq_trans (matMul_hcat_vcat (Γ := Γ) W P (identityMat p) (zeroMat q p) b p q p)
    (matEq_trans (matAdd_congr_matEq (matMul_id_right W b p) (matMul_zero_right b q p P))
      (matAdd_zero_right W b p))
  have nil := matEq_trans (matMul_blockDiag_vcat (Γ := Γ) (zeroMat p p) C (identityMat p)
    (zeroMat q p) p q p) (matEq_trans (matEq_vcatMat (matMul_id_right _ p p)
      (matMul_zero_right q q p C)) (vcat_zero p q p))
  refine matEq_trans (matMul_add_left _ _ _ (p+q) (p+q) p)
    (matEq_trans (matAdd_congr_matEq ?_ nil) (matAdd_zero_right _ (p+q) p))
  exact matEq_trans (matMul_assoc _ _ _ (p+q) b (p+q) p) (matMul_congr_right _ _ _ _ cols)

def borderReader (J C W P b p q : PTm n) :=
  let H := bordered J C W P b p q
  let X := pairRows J (hcatMat W P b p q) b (p+q)
  matMul (upper p q) (matMul (ratInv H (p+q)) X (p+q) (p+q) b) p (p+q) b

theorem border_reader (nz : Γ ⊢[PRAAx] nonzero (determinant (bordered J C W P b p q) (p+q))) :
    Γ ⊢[PRAAx] matEq (matMul (borderReader J C W P b p q) W p b p) (identityMat p) p p := by
  let H := bordered J C W P b p q
  let D := ratInv H (p+q)
  have back := matEq_trans (matEq_symm (matMul_assoc D H (initial p q) (p+q) (p+q) (p+q) p))
    (matEq_trans (matMul_congr_left _ _ _ _ (ratInv_mul_left H (p+q) nz)) (matMul_id_left _ _ _))
  refine matEq_trans (matMul_assoc _ _ _ p (p+q) b p)
    (matEq_trans (matMul_congr_right _ _ _ _ ?_) (top _ (zeroMat q p) p q p))
  exact matEq_trans (matMul_assoc D _ _ (p+q) (p+q) b p)
    (matEq_trans (matMul_congr_right D _ _ _ (matEq_symm (border_columns J C W P b p q))) back)

#print axioms border_columns
#print axioms border_reader

end LeanProofs.IPRA.Analysis.RationalBorderMetric
