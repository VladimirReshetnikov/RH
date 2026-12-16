import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralSplitting
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSurjectiveSection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockPartitions

/-! # Rank and nullity of the first row block of an invertible matrix -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open RationalBlockMatrices (vcatMat)
open RationalBlockPartitions (top upper)
open RationalBlockTriangular (zeroMat)
open RationalIntegralProjection (rank surjective)
open RationalIntegralSplitting (nullity construct)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem full_constraint {R B a b d : PTm n} (dim : Γ ⊢[PRAAx] d ≐ a+b)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (vcatMat R B a b d) d)) :
    Γ ⊢[PRAAx] rank R a d ≐ a ⋏ nullity R a d ≐ b := by
  let S := vcatMat R B a b d
  let J := vcatMat (identityMat a) (zeroMat b a) a b a
  have first := top (Γ := Γ) R B a b d
  have unit := top (Γ := Γ) (identityMat a) (zeroMat b a) a b a
  ipra_rw [← dim] at first using [subst_matEq,subst_matMul]
  ipra_rw [← dim] at unit using [subst_matEq,subst_matMul]
  have lift := matEq_trans (matEq_symm (matMul_assoc S (ratInv S d) J d d d a))
    (matEq_trans (matMul_congr_left J d d a (ratInv_mul_right S d nz)) (matMul_id_left J d a))
  have inv := matEq_trans (matMul_congr_left (matMul (ratInv S d) J d d a) a d a (matEq_symm first))
    (matEq_trans (matMul_assoc (upper a b) S _ a d d a)
      (matEq_trans (matMul_congr_right _ a d a lift) unit))
  have full := (surjective inv).andE₁
  have width := (construct (Γ := Γ) R a d).andE₁.eqTrans (congrAdd (.eqRefl _) full)
  exact .andI full (add_right_cancel (width.eqSymm.eqTrans (dim.eqTrans (add_comm a b))))

#print axioms full_constraint

end LeanProofs.IPRA.Analysis.RationalMetricGraph
