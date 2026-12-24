import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrecisionCongruence
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalVectorWitness
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAction

/-! # Multiplying scaled column relations in a commutative order

Given AX = uY and BZ = vW, the product matrix AB carries the
algebra product XZ to (uv)YW. No choice of basis for an ideal
or comparison of column codes is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalBlockRank (regular_comm)
open RationalDivision (rationalEq_refl)
open RationalLocalInversion (scaleMat scaleMat_mul_right scaleMat_mul_left scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixValuation (nat_scale_mul)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (isCommRatAlg inRegAlg algMul regRep inRegAlg_regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B E e m X Y Z W u v r : PTm n}

theorem interchange (A Z r : PTm n)
    (comm : Γ ⊢[PRAAx] matEq (matMul B X m m m) (matMul X B m m m) m m) :
    Γ ⊢[PRAAx] matEq (matMul (matMul A B m m m) (matMul X Z m m r) m m r)
      (matMul (matMul A X m m m) (matMul B Z m m r) m m r) m r := by
  ipra_mat_expr [comm]

theorem scaled_pair (u v Y W m r : PTm n) :
    Γ ⊢[PRAAx] matEq
      (matMul (scaleMat (natCode u) Y m m) (scaleMat (natCode v) W m r) m m r)
      (scaleMat (natCode (u*v)) (matMul Y W m m r) m r) m r :=
  matEq_trans (scaleMat_mul_right _ _ _ _ _ _)
    (matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) (scaleMat_mul_left _ _ _ _ _ _))
      (nat_scale_mul _ _ _ _ _))

theorem multiply_relations (alg : Γ ⊢[PRAAx] isCommRatAlg E e m)
    (ra : Γ ⊢[PRAAx] inRegAlg E e m A) (rb : Γ ⊢[PRAAx] inRegAlg E e m B)
    (x : Γ ⊢[PRAAx] matEq (matMul A X m m one) (scaleMat (natCode u) Y m one) m one)
    (z : Γ ⊢[PRAAx] matEq (matMul B Z m m one) (scaleMat (natCode v) W m one) m one) :
    Γ ⊢[PRAAx] matEq (matMul (matMul A B m m m) (algMul E m X Z) m m one)
      (scaleMat (natCode (u*v)) (algMul E m Y W) m one) m one := by
  have comm := regular_comm alg rb (inRegAlg_regRep E e m X alg.andE₁)
  exact matEq_trans (interchange A Z one comm)
    (matEq_trans (matEq_matMul (lift_regular_relation alg.andE₁ ra x) z)
      (scaled_pair u v (regRep E m Y) W m one))

#print axioms interchange
#print axioms scaled_pair
#print axioms multiply_relations

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
