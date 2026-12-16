import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceAndProjectors

/-! # Updating a section along prescribed columns

The update Z + Y (P Y)⁻¹ (W − P Z) solves the row equation for P.
It leaves all equations whose rows annihilate Y unchanged. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open RationalBlockTriangular (matAdd subst_matAdd matAdd_congr_matEq matAdd_comm matAdd_zero_right
  zeroMat matMul_zero_left)
open RationalLocalExceptional (matMul_add_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matAdd_sub_cancel)
open RationalPositiveDefiniteInverse (ratInv subst_ratInv ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A Y P a q d : PTm n}

def adjust (Z Y P W q d b : PTm n) :=
  matAdd Z (matMul Y (matMul (ratInv (matMul P Y q d q) q)
    (matSub W (matMul P Z q d b) q b) q q b) d q b) d b

ipra_subst adjust [subst_matAdd,subst_matMul,subst_ratInv,subst_matSub]

theorem adjust_solve (Z W b : PTm n)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (matMul P Y q d q) q)) :
    Γ ⊢[PRAAx] matEq (matMul P (adjust Z Y P W q d b) q d b) W q b := by
  let D := matMul P Y q d q
  let R := matSub W (matMul P Z q d b) q b
  have solve := matEq_trans (matEq_symm (matMul_assoc D (ratInv D q) R q q q b))
    (matEq_trans (matMul_congr_left R q q b (ratInv_mul_right D q nz)) (matMul_id_left R q b))
  refine matEq_trans (matMul_add_right P Z _ q d b) ?_
  refine matEq_trans (matAdd_congr_matEq (matEq_refl _ q b)
    (matEq_trans (matEq_symm (matMul_assoc P Y _ q d q b)) solve)) ?_
  exact matEq_trans (matAdd_comm _ R q b) (matAdd_sub_cancel W _ q b)

theorem adjust_keep (Z P W b : PTm n)
    (ker : Γ ⊢[PRAAx] matEq (matMul A Y a d q) (zeroMat a q) a q) :
    Γ ⊢[PRAAx] matEq (matMul A (adjust Z Y P W q d b) a d b) (matMul A Z a d b) a b := by
  refine matEq_trans (matMul_add_right A Z _ a d b) ?_
  refine matEq_trans (matAdd_congr_matEq (matEq_refl _ a b) ?_) (matAdd_zero_right _ a b)
  exact matEq_trans (matEq_symm (matMul_assoc A Y _ a d q b))
    (matEq_trans (matMul_congr_left _ a q b ker) (matMul_zero_left a q b _))

#print axioms adjust_solve
#print axioms adjust_keep

end LeanProofs.IPRA.Analysis.RationalMetricGraph
