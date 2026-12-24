import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBlockTriangular
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAlgebraDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPositiveDefiniteEquivalence

/-! # Passing from a column relation to multiplication matrices

For a unital associative algebra the regular representation sends
L(β) Y = u X to L(β) L(Y) = u L(X). In a field, any nonzero
column X has a nonzero determinant of multiplication. -/

set_option autoImplicit false
set_option maxHeartbeats 510000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalBlockAlgebraDeterminant (isRatField isRatField_zero_or_nonzero_regRep)
open RationalBlockTriangular (matMul_zero_left)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra (matEq matMul matEq_symm matEq_trans matMul_congr_left)
open RationalOrthogonalBasis (vecZero)
open RationalPositiveDefiniteEquivalence (vecZero_congr_matEq vecZero_zeroMat)
open RationalPrimeValuation (nonzero)
open RationalStarAlgebraTraceForm (regRep isRatAlg inRegAlg algCoords_regRep algNorm regRep_algMul
  regRep_congr_matEq regRep_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e m L X Y β u : PTm n}

theorem lift_relation (alg : Γ ⊢[PRAAx] isRatAlg E e m)
    (rel : Γ ⊢[PRAAx] matEq (matMul (regRep E m β) Y m m one) (scaleMat u X m one) m one) :
    Γ ⊢[PRAAx] matEq (matMul (regRep E m β) (regRep E m Y) m m m)
      (scaleMat u (regRep E m X) m m) m m :=
  matEq_trans (matEq_symm (regRep_algMul E e m β Y alg))
    (matEq_trans (regRep_congr_matEq (E := E) rel) (regRep_scale u E m X))

/-- Lift a column equation without changing the code for its left matrix. -/
theorem lift_regular_relation (alg : Γ ⊢[PRAAx] isRatAlg E e m)
    (reg : Γ ⊢[PRAAx] inRegAlg E e m L)
    (rel : Γ ⊢[PRAAx] matEq (matMul L Y m m one) (scaleMat u X m one) m one) :
    Γ ⊢[PRAAx] matEq (matMul L (regRep E m Y) m m m) (scaleMat u (regRep E m X) m m) m m := by
  unfold inRegAlg at reg
  exact matEq_trans (matMul_congr_left (regRep E m Y) m m m reg)
    (lift_relation alg (matEq_trans (matMul_congr_left Y m m one (matEq_symm reg)) rel))

theorem norm_nonzero (field : Γ ⊢[PRAAx] isRatField E e m)
    (live : Γ ⊢[PRAAx] neg (vecZero X m)) :
    Γ ⊢[PRAAx] nonzero (algNorm E m X) := by
  have read := algCoords_regRep E e m X field.andE₁.andE₁
  ipra_cases isRatField_zero_or_nonzero_regRep field X as [zeroRep,nz] with [read,live]
  · have zeroColumn := matEq_trans (matEq_symm (matMul_zero_left m m one e))
      (matEq_trans (matMul_congr_left e m m one (matEq_symm zeroRep)) read)
    exact .botE _ (live.impE (vecZero_congr_matEq zeroColumn (vecZero_zeroMat m)))
  · exact nz

#print axioms lift_relation
#print axioms lift_regular_relation
#print axioms norm_nonzero

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
