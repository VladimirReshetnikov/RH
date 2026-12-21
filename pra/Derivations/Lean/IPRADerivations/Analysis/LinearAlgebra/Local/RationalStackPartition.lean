import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBlockTriangular
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRowPartition
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTranspose

/-! # Regrouping vertical stacks by transposing horizontal partitions -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.Analysis.RationalStackPartition

open_ipra
open GaussianRationalRowIndependence (subst_transpose)
open RationalBlockMatrices (vcatMat subst_vcatMat subst_hcatMat)
open RationalBlockTriangular (transpose_vcatMat matEq_hcatMat)
open RationalMatrixTranspose (matEq_of_transpose)
open RationalMatrixAlgebra (matEq subst_matEq matEq_trans matEq_symm matEq_refl)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem assoc (X Y Z p q r b : PTm n) :
    Γ ⊢[PRAAx] matEq (vcatMat (vcatMat X Y p q b) Z (p+q) r b)
      (vcatMat X (vcatMat Y Z q r b) p (q+r) b) (p+q+r) b := by
  have left := matEq_trans (transpose_vcatMat (Γ := Γ) (vcatMat X Y p q b) Z (p+q) r b)
    (matEq_hcatMat (transpose_vcatMat X Y p q b) (matEq_refl _ b r))
  have right := matEq_trans (transpose_vcatMat (Γ := Γ) X (vcatMat Y Z q r b) p (q+r) b)
    (matEq_hcatMat (matEq_refl _ b p) (transpose_vcatMat Y Z q r b))
  ipra_rw [(add_assoc p q r).eqSymm] at right using [subst_matEq,subst_transpose,subst_vcatMat,subst_hcatMat]
  exact matEq_of_transpose (matEq_trans left
    (matEq_trans (RationalRowPartition.assoc _ _ _ b p q r) (matEq_symm right)))

theorem empty_bottom (X Y p b : PTm n) :
    Γ ⊢[PRAAx] matEq (vcatMat X Y p zero b) X p b := by
  have eq := transpose_vcatMat (Γ := Γ) X Y p zero b
  ipra_rw [add_zero p] at eq using [subst_matEq,subst_transpose,subst_vcatMat,subst_hcatMat]
  exact matEq_of_transpose (matEq_trans eq (RationalRowPartition.empty_right _ _ b p))

theorem empty_top (X Y p b : PTm n) :
    Γ ⊢[PRAAx] matEq (vcatMat X Y zero p b) Y p b := by
  have eq := transpose_vcatMat (Γ := Γ) X Y zero p b
  ipra_rw [zero_add p] at eq using [subst_matEq,subst_transpose,subst_vcatMat,subst_hcatMat]
  exact matEq_of_transpose (matEq_trans eq (RationalRowPartition.empty_left _ _ b p))

#print axioms assoc
#print axioms empty_bottom
#print axioms empty_top

end LeanProofs.IPRA.Analysis.RationalStackPartition
