import IPRADerivations.Analysis.RationalArithmetic.Powers.RationalPowerBounds.RationalPowerExponent
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSylvesterDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdempotentBasis
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNaturalScaling
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixScalingLaws

/-! # The determinant of a shifted rational idempotent

For a splitting Q = BL with LB = I, switch the two factors cB and L
by Sylvester's identity. This computes det(I + cQ) without choosing a
complement to the image of Q or assuming that Q is orthogonal. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.RationalIdempotentBasis

open_ipra
open GaussianRationalSyntheticBounds (natCode_congr)
open RationalMatrixTraceAndProjectors (matTrace)
open RationalPowerOrder (exponent_injective)
open RationalArgmin (rationalEq)
open RationalArithmetic (add)
open RationalBlockTriangular (matAdd matAdd_congr_matEq)
open RationalDivision (positive rationalEq_refl rationalEq_symm rationalEq_trans)
open RationalGaussianEmbedding (scalarOne)
open RationalIndependentColumns (idempotent)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scaleMat_one scaleMat_congr_matEq scaleMat_mul_right
  scaleMat_mul_left scaleMat_eq_mul_left scalarMat determinant_scalarMat)
open RationalNaturalScaling (scalar_add)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalScalarPowerGaussianEmbedding (power)

variable {n : ℕ} {Γ : List (Fm PTm n)} {Q m : PTm n}

/-- Use any supplied splitting of Q, with the number of columns of B as exponent. -/
theorem determinant_shift_of_split (c : PTm n) {B L r : PTm n}
    (hBL : Γ ⊢[PRAAx] matEq (matMul B L m r m) Q m m)
    (hLB : Γ ⊢[PRAAx] matEq (matMul L B r m r) (identityMat r) r r) :
    Γ ⊢[PRAAx] rationalEq
      (determinant (matAdd (identityMat m) (scaleMat c Q m m) m m) m)
      (power (add scalarOne c) r) := by
  let X := scaleMat c B m r
  let I := identityMat r
  let s := add scalarOne c
  have xl : Γ ⊢[PRAAx] matEq (matMul X L m r m) (scaleMat c Q m m) m m :=
    matEq_trans (scaleMat_mul_right c B L m r m) (scaleMat_congr_matEq (rationalEq_refl c) hBL)
  have lx : Γ ⊢[PRAAx] matEq (matMul L X r m r) (scaleMat c I r r) r r :=
    matEq_trans (scaleMat_mul_left c L B r m r) (scaleMat_congr_matEq (rationalEq_refl c) hLB)
  have scalar : Γ ⊢[PRAAx] matEq (matAdd I (matMul L X r m r) r r) (scalarMat s r) r r :=
    ipra_chain matEq_trans [matAdd_congr_matEq (matEq_symm (scaleMat_one I r r)) lx,
      scalar_add scalarOne c I r r, scaleMat_eq_mul_left s I r r,
      matMul_id_right (scalarMat s r) r r]
  exact ipra_chain rationalEq_trans [
    determinant_congr_matEq _ _ _ (matAdd_congr_matEq (matEq_refl (identityMat m) m m)
      (matEq_symm xl)),
    determinant_identity_add_matMul_comm X L m r,
    determinant_congr_matEq _ _ _ scalar, determinant_scalarMat s r]

/-- The computed rank is the exponent for every idempotent Q and every scalar c. -/
theorem determinant_shift (c : PTm n) (h : Γ ⊢[PRAAx] idempotent Q m) :
    Γ ⊢[PRAAx] rationalEq
      (determinant (matAdd (identityMat m) (scaleMat c Q m m) m m) m)
      (power (add scalarOne c) (rank Q m)) :=
  determinant_shift_of_split c (split h).andE₁ (split h).andE₂

/-- A single common positive shift suffices to recover equality of traces,
even for projections on spaces of different dimensions. -/
theorem trace_eq_of_determinant_shift {c P k : PTm n} (hc : Γ ⊢[PRAAx] positive c)
    (hQ : Γ ⊢[PRAAx] idempotent Q m) (hP : Γ ⊢[PRAAx] idempotent P k)
    (h : Γ ⊢[PRAAx] rationalEq
      (determinant (matAdd (identityMat m) (scaleMat c Q m m) m m) m)
      (determinant (matAdd (identityMat k) (scaleMat c P k k) k k) k)) :
    Γ ⊢[PRAAx] matTrace Q m ≐ matTrace P k := by
  have powers := ipra_chain rationalEq_trans [
    rationalEq_symm (determinant_shift c hQ), h, determinant_shift c hP]
  exact (trace hQ).eqTrans ((natCode_congr (exponent_injective hc powers)).eqTrans (trace hP).eqSymm)

#print axioms determinant_shift_of_split
#print axioms determinant_shift
#print axioms trace_eq_of_determinant_shift

end LeanProofs.IPRA.Analysis.RationalIdempotentBasis
