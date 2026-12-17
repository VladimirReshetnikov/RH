import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSourceKernel
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePlaneCoordinates

/-! # Project the frame by its first hyperbolic coordinate

This is the constraint already present in the lattice chart. It kills
the standard isotropic columns and is unchanged by the common transport. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open RationalBlockMatrices (hcatMat)
open RationalBlockPartitions (upper lower)
open RationalBlockTriangular (zeroMat matEq_hcatMat matMul_zero_right matMul_zero_left)
open RationalLocalJacobi (hcatMat_zeroMat)
open RationalLocalLattice (matMul_hcat_right matMul_hcat_blockDiag)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p h r d : PTm n}

theorem constraint_rows (M p h r : PTm n) :
    let d := p+h+(r+r)
    Γ ⊢[PRAAx] matEq (rows M p h r).constraint
      (hcatMat (zeroMat r (p+h)) (upper r r) r (p+h) (r+r)) r d := by
  intro d
  exact matEq_trans (matMul_hcat_right (upper r r) _ _ r (r+r) (p+h) (r+r))
    (matEq_hcatMat (matMul_zero_right _ _ _ _) (matMul_id_right _ _ _))

theorem constraint_kernel (M : PTm n) (dim : Γ ⊢[PRAAx] d ≐ p+h+(r+r)) :
    Γ ⊢[PRAAx] matEq (matMul (rows M p h r).constraint (standardColumns p h r d) r d r)
      (zeroMat r r) r r := by
  have eq := matEq_trans (constraint_rows (Γ := Γ) M p h r)
    (matEq_hcatMat (matEq_symm (hcatMat_zeroMat r p h)) (matEq_refl _ _ _))
  have row := RationalLocalJacobi.matEq_dim_congr (.eqRefl r) dim.eqSymm eq
  exact matEq_trans (matMul_congr_left _ r d r row)
    (projection_kernel (zeroMat r p) (zeroMat r h) (identityMat r) r dim)

theorem fixed_constraint (M A B : PTm n) (dim : Γ ⊢[PRAAx] d ≐ p+h+(r+r)) :
    let C := (rows M p h r).constraint
    Γ ⊢[PRAAx] matEq (matMul C (extendPositive A B p h r) r d d) C r d := by
  intro C
  ipra_rw [dim] using [subst_matEq,subst_matMul]
  have eq := constraint_rows (Γ := Γ) M p h r
  exact matEq_trans (matMul_congr_left _ _ _ _ eq)
    (matEq_trans (matMul_hcat_blockDiag _ _ _ _ r (p+h) (r+r))
      (matEq_trans (matEq_hcatMat (matMul_zero_left _ _ _ _) (matMul_id_right _ _ _)) (matEq_symm eq)))

#print axioms constraint_kernel
#print axioms fixed_constraint

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
