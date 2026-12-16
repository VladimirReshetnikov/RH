import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramResidueLift

import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

/-! # Changing a matrix lift by an integral correction

If P F = U J, a lift E of U − V moves F into the fiber over V J.
No invertibility or rank hypothesis on J is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 9900

namespace LeanProofs.IPRA.Analysis.RationalMetricPairing

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalCosetCode (Family congruent subst_congruent witness subst_witness)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalIntegralAdjugate (weight subst_weight)
open RationalIntegralBlocks (integerRect subst_integerRect integer_mul)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {G X Y U V b p Q : PTm n}
open RationalBlockTriangular (matAdd_comm)
open RationalMatrixTraceAndProjectors (matMul_sub_right matMul_sub_left matSub_congr_matEq
  matAdd_sub_cancel)
open private matSub_add_cancel from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

variable {P E F J r t : PTm n}

def shiftLift (F E J b r t : PTm n) := matSub F (matMul E J b r t) b t

ipra_subst shiftLift [subst_matSub,subst_matMul]

theorem shift_eq (hf : Γ ⊢[PRAAx] matEq (matMul P F p b t) (matMul U J p r t) p t)
    (he : Γ ⊢[PRAAx] matEq (matMul P E p b r) (matSub U V p r) p r) :
    Γ ⊢[PRAAx] matEq (matMul P (shiftLift F E J b r t) p b t) (matMul V J p r t) p t := by
  let A := matMul U J p r t
  let B := matMul V J p r t
  let D := matSub A B p t
  have e := matEq_trans (matEq_symm (matMul_assoc P E J p b r t))
    (matEq_trans (matMul_congr_left J p r t he) (matMul_sub_left U V J p r t))
  have a := matEq_trans (matAdd_comm (Γ := Γ) B D p t) (matAdd_sub_cancel A B p t)
  exact matEq_trans (matMul_sub_right _ _ _ _ _ _)
    (matEq_trans (matSub_congr_matEq (matEq_trans hf (matEq_symm a)) e)
      (matSub_add_cancel B D p t))

#print axioms shift_eq

end LeanProofs.IPRA.Analysis.RationalMetricPairing
