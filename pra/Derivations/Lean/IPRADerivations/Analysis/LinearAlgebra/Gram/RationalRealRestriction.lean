import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixExpressions
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalStarFixed
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRepeatedDet

/-! # Norms of fixed elements in a quadratic extension

J spans the fixed part. The projection JL agrees with the
identity there because its error factors through 1 − C.
Multiplication by another field element supplies a second
copy of the same action on complementary columns. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.Analysis.RationalCoupled

open_ipra
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalBlockMatrices (hcatMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (algNorm regRep isStarAlg algStar regRep_comm)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a C h f D J L R i X : PTm n}

def fixedBasis (E C h f J L R i : PTm n) :=
  h ≐ f+f ⋏ matEq (matMul C J h h f) J h f ⋏
    matEq (matMul J L h f h)
      (matSub (identityMat h) (matMul R (matSub (identityMat h) C h h) h h h) h h) h h ⋏
    nonzero (determinant (hcatMat J (matMul (regRep E h i) J h h f) h f f) h)

def restriction (X J L h f : PTm n) := matMul L (matMul X J h h f) f h f

theorem restrict_fixed (basis : Γ ⊢[PRAAx] fixedBasis E C h f J L R i)
    (comm : Γ ⊢[PRAAx] matEq (matMul C X h h h) (matMul X C h h h) h h) :
    Γ ⊢[PRAAx] matEq (matMul X J h h f) (matMul J (restriction X J L h f) h f f) h f := by
  unfold restriction
  ipra_mat_expr [basis.andE₂.andE₂.andE₁, comm, basis.andE₂.andE₁]

theorem fixed_norm (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (basis : Γ ⊢[PRAAx] fixedBasis E C h f J L R i)
    (fixed : Γ ⊢[PRAAx] matEq (algStar C h D) D h one) :
    let d := determinant (restriction (regRep E h D) J L h f) f
    Γ ⊢[PRAAx] rationalEq (algNorm E h D) (multiply d d) :=
  repeated_det basis.andE₁ basis.andE₂.andE₂.andE₂ (regRep_comm E a h D i star.andE₁)
    (restrict_fixed basis (commute_of_fixed star fixed))

#print axioms fixed_norm

end LeanProofs.IPRA.Analysis.RationalCoupled
