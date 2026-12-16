import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSkewSolution
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalExceptional

/-! # Cancellation in the skew correction on prescribed columns -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 9900

namespace LeanProofs.IPRA.Analysis.RationalSkew

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalBlockTriangular (matAdd subst_matAdd matAdd_congr_matEq zeroMat subst_zeroMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_congr_matEq matMul_sub_left
  transpose_matSub transpose_matAdd matSub_zero_right)
open RationalLocalOptimalCarry (transpose_matMul transpose_transpose transpose_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P X A D K B C p r : PTm n}
open RationalBlockTriangular (matMul_zero_left matMul_zero_right)
open RationalLocalExceptional (matMul_add_left matMul_add_right)

private theorem product {U : PTm n} (A X : PTm n)
    (act : Γ ⊢[PRAAx] matEq (matMul U P p p r) (matMul D K p r r) p r) :
    Γ ⊢[PRAAx] matEq (matMul (cross (matMul X A p r p) U p p) P p p r)
      (matMul (transpose A r p) (matMul (cross X D p r) K r r r) p r r) p r := by
  refine matEq_trans (matMul_assoc _ U P p p p r) ?_
  refine matEq_trans (matMul_congr_right _ p p r act) ?_
  refine matEq_trans (matMul_congr_left _ p p r (transpose_matMul X A p r p)) ?_
  exact matEq_trans (matMul_assoc _ _ _ p r p r)
    (matMul_congr_right _ p r r (matEq_symm (matMul_assoc _ D K r p r r)))

theorem cancellation (h : Γ ⊢[PRAAx] skew (cross P X p r) r)
    (act : Γ ⊢[PRAAx] matEq (matMul D P p p r) (matMul P K p r r) p r)
    (solve : Γ ⊢[PRAAx] matEq (matMul (matMul X A p r p) P p p r) (matMul X K p r r) p r) :
    let U := matMul X A p r p
    let B := matMul (transpose D p p) U p p p
    let C := cross (matMul P A p r p) U p p
    Γ ⊢[PRAAx] matEq (matMul (matAdd (transpose B p p) C p p) P p p r) (zeroMat p r) p r := by
  intro U B C
  have pair := matEq_trans (matAdd_congr_matEq (matEq_symm (flip P X p r))
    (matEq_refl (cross P X p r) r r)) h
  have left := matEq_trans (matMul_congr_left P p p r (flip D U p p)) (product A X act)
  refine matEq_trans (matMul_add_left _ C P p p r) ?_
  refine matEq_trans (matAdd_congr_matEq left (product A P solve)) ?_
  refine matEq_trans (matEq_symm (matMul_add_right _ _ _ p r r)) (matEq_trans
    (matMul_congr_right _ p r r ?_) (matMul_zero_right p r r _))
  exact matEq_trans (matEq_symm (matMul_add_left _ _ _ r r r))
    (matEq_trans (matMul_congr_left K r r r pair) (matMul_zero_left r r r K))

theorem solution_mul (h : Γ ⊢[PRAAx] skew (cross P X p r) r)
    (act : Γ ⊢[PRAAx] matEq (matMul D P p p r) (matMul P K p r r) p r)
    (solve : Γ ⊢[PRAAx] matEq (matMul (matMul X A p r p) P p p r) (matMul X K p r r) p r) :
    Γ ⊢[PRAAx] matEq (matMul (solution P X A D p r) P p p r)
      (matMul (transpose D p p) (matMul X K p r r) p p r) p r := by
  refine matEq_trans (matMul_sub_left _ _ P p p r) ?_
  have left := matEq_trans (matMul_assoc (transpose D p p) _ P p p p r)
    (matMul_congr_right _ p p r solve)
  exact matEq_trans (matSub_congr_matEq left (cancellation h act solve)) (matSub_zero_right _ p r)

#print axioms solution_mul

end LeanProofs.IPRA.Analysis.RationalSkew
