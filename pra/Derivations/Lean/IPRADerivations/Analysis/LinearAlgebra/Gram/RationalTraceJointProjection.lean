import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceConstraintProjection
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceNegativeTransport
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStackedKernel

/-! # Project simultaneously to the constraint and the negative row

Both rows kill the standard isotropic space and both are fixed by the
positive transport. Keeping the negative row gives additional information
when testing the kernel of the projected motion. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open RationalBlockMatrices (vcatMat)
open RationalBlockPartitions (lower)
open RationalBlockRank (stack_zero)
open RationalBlockTriangular (zeroMat matMul_vcat_left matEq_vcatMat)
open RationalLocalLattice (matMul_hcat_right)
open RationalMatrixAlgebra
open RationalMetricGraph (Coordinates)

variable {n : ℕ} {Γ : List (Fm PTm n)} {g t h d p r : PTm n}

def jointProjection (x : Coordinates n) (r h d : PTm n) :=
  vcatMat x.constraint x.negPart r h d

theorem negative_kernel (A : PTm n) (dim : Γ ⊢[PRAAx] d ≐ p+h+(r+r)) :
    Γ ⊢[PRAAx] matEq (matMul (rows A p h r).negPart (standardColumns p h r d) h d r)
      (zeroMat h r) h r := by
  have eq := matMul_hcat_right (Γ := Γ) (lower p h) A (zeroMat (p+h) (r+r)) h (p+h) (p+h) (r+r)
  let B := matMul (lower p h) A h (p+h) (p+h)
  have split := RationalLocalDefect.matEq_hcat_subMat (Γ := Γ) B h p h
  have row := matEq_trans eq (RationalBlockTriangular.matEq_hcatMat split
    (matEq_trans (RationalBlockTriangular.matMul_zero_right _ _ _ _)
      (matEq_symm (RationalLocalJacobi.hcatMat_zeroMat h r r))))
  have matchDim := RationalLocalJacobi.matEq_dim_congr (.eqRefl h) dim.eqSymm row
  exact matEq_trans (matMul_congr_left _ _ _ _ matchDim) (projection_kernel _ _ _ _ dim)

theorem joint_kernel (A : PTm n) (dim : Γ ⊢[PRAAx] d ≐ p+h+(r+r)) :
    Γ ⊢[PRAAx] matEq (matMul (jointProjection (rows A p h r) r h d)
      (standardColumns p h r d) (r+h) d r) (zeroMat (r+h) r) (r+h) r :=
  stack_zero (constraint_kernel A dim) (negative_kernel A dim)

theorem fixed_joint (P N A : PTm n) (pos : Γ ⊢[PRAAx] le one g)
    (dim : Γ ⊢[PRAAx] d ≐ g*h+h+(t*h+t*h)) :
    let x := coordinates P N g t h
    let F := jointProjection x (t*h) h d
    Γ ⊢[PRAAx] matEq (matMul F (positiveAction A N g t h) (t*h+h) d d) F (t*h+h) d := by
  intro x F
  have eq : Γ ⊢[PRAAx] g ≐ monus g one+one := (eq_add_of_le pos).eqTrans (add_comm _ _)
  have size := (congrMul eq (.eqRefl h)).eqTrans (show Γ ⊢[PRAAx] (monus g one+one)*h ≐ monus g one*h+h by ipra_ring)
  have neg : Γ ⊢[PRAAx] matEq (matMul x.negPart (positiveAction A N g t h) h d d) x.negPart h d := by
    ipra_rw [dim] using [subst_matEq,subst_matMul]
    exact fixed_negative P N A (t*h) size
  exact matEq_trans (matMul_vcat_left _ _ _ (t*h) h d d)
    (matEq_vcatMat (fixed_constraint _ _ _ dim) neg)

#print axioms joint_kernel
#print axioms fixed_joint

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
