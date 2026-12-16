import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities

/-! # Orthogonality from separation in the source space

Only the source metric must be invertible. Cyclicity of the trace
moves the self-adjoint map to the right of the other matrix. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalLE rationalLE_congr reflexive)
open RationalBlockTriangular (zeroMat matMul_zero_right)
open RationalMatrixAlgebra (matEq matEq_refl matEq_trans matEq_symm matMul matMul_assoc
  matMul_congr_left)
open RationalMatrixTraceAndProjectors (matTrace_congr_matEq matTrace_zero matTrace_mul_cyclic
  metricAdjoint_eq_of_self_adjoint)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalPrimeValuation (nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H P A B M N : PTm n}

theorem hsInner_transfer_right (G A B M : PTm n)
    (nz : Γ ⊢[PRAAx] nonzero (determinant H N)) (hP : Γ ⊢[PRAAx] selfAdjoint H P N) :
    Γ ⊢[PRAAx] hsInner G H (matMul A P M N N) B M N ≐ hsInner G H A (matMul B P M N N) M N := by
  let U := rectMetricAdjoint G H A M N
  have adj := matEq_trans (rectMetricAdjoint_mul G H H A P M N N nz)
    (matMul_congr_left U N N M (metricAdjoint_eq_of_self_adjoint H P N nz hP))
  refine (matTrace_congr_matEq (matMul_congr_left B N M N adj)).eqTrans ?_
  refine (matTrace_mul_cyclic (matMul P U N N M) B N M).eqTrans ?_
  exact (matTrace_congr_matEq (matEq_symm (matMul_assoc B P U M N N M))).eqTrans
    (matTrace_mul_cyclic (matMul B P M N N) U M N)

theorem separated_right_eq (nz : Γ ⊢[PRAAx] nonzero (determinant H N))
    (hP : Γ ⊢[PRAAx] selfAdjoint H P N)
    (ha : Γ ⊢[PRAAx] matEq (matMul A P M N N) A M N)
    (hb : Γ ⊢[PRAAx] matEq (matMul B P M N N) (zeroMat M N) M N) :
    Γ ⊢[PRAAx] hsInner G H A B M N ≐ natCode zero := by
  refine (hsInner_congr_matEq (matEq_symm ha) (matEq_refl B M N)).eqTrans ?_
  refine (hsInner_transfer_right G A B M nz hP).eqTrans ?_
  refine (hsInner_congr_matEq (matEq_refl A M N) hb).eqTrans ?_
  exact (matTrace_congr_matEq (matMul_zero_right _ _ _ _)).eqTrans (matTrace_zero N)

theorem separated_right (nz : Γ ⊢[PRAAx] nonzero (determinant H N))
    (hP : Γ ⊢[PRAAx] orthProjector H P N)
    (ha : Γ ⊢[PRAAx] matEq (matMul A P M N N) A M N)
    (hb : Γ ⊢[PRAAx] matEq (matMul B P M N N) (zeroMat M N) M N) :
    Γ ⊢[PRAAx] rationalLE (hsInner G H A B M N) (natCode zero) :=
  rationalLE_congr (separated_right_eq nz hP.andE₂ ha hb).eqSymm (.eqRefl _) (reflexive _)

#print axioms separated_right

end LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities
