import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSkewSandwich

/-! # Recover skew symmetry from a change of basis

A rectangular change of columns preserves skew symmetry. For a
nonsingular square change, applying this to its inverse gives the converse. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSkew

open_ipra
open RationalBlockTriangular (matAdd_congr_matEq matMul_zero_left matMul_zero_right)
open RationalLocalExceptional (matMul_add_left matMul_add_right)
open RationalLocalOptimalCarry (transpose_congr_matEq)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P X K B C p r : PTm n}

theorem congr (eq : Γ ⊢[PRAAx] matEq B C p p) (h : Γ ⊢[PRAAx] skew B p) :
    Γ ⊢[PRAAx] skew C p :=
  matEq_trans (matEq_symm (matAdd_congr_matEq (transpose_congr_matEq eq) eq)) h

theorem of_pullback (nz : Γ ⊢[PRAAx] nonzero (determinant K r))
    (h : Γ ⊢[PRAAx] skew (cross (matMul P K p r r) (matMul X K p r r) p r) r) :
    Γ ⊢[PRAAx] skew (cross P X p r) r := by
  have undo (Y : PTm n) := matEq_trans (matMul_assoc Y K (ratInv K r) p r r r)
    (matEq_trans (matMul_congr_right Y p r r (ratInv_mul_right K r nz)) (matMul_id_right Y p r))
  refine congr ?_ (sandwich_rect (ratInv K r) r h)
  exact matEq_trans (matMul_congr_right _ r p r (undo X))
    (matMul_congr_left X r p r (transpose_congr_matEq (undo P)))

#print axioms congr
#print axioms of_pullback

end LeanProofs.IPRA.Analysis.RationalSkew
