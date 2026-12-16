import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCosetCode
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDualClearing

/-! # The kernel of the adjugate test is precisely the original lattice

For d = |det A|, solve adj(A) x = 0 modulo d. The columns of A
satisfy the congruence. Conversely every column of the computed
basis belongs to the lattice of A with the computed quotient as
its coordinates. Thus the two bases have equal absolute determinant. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 9600

namespace LeanProofs.IPRA.Analysis.RationalCosetCode

open_ipra
open RationalIntegralBlocks (integerRect subst_integerRect integer_mul integer_identity integer_add integer_neg)
open RationalMatrixAlgebra
open RationalBlockTriangular (matAdd subst_matAdd matAdd_congr_matEq matAdd_assoc matAdd_comm)
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_congr_matEq matMul_sub_right)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalIntegralAdjugate (weight subst_weight adj subst_adj)
open RationalSingleRestriction (subst_basis)
open RationalCyclicLift (gen coeff tail subst_gen subst_coeff subst_tail)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B X Y S T W M p q k U V D r z : PTm n}
variable {a b u v : PTm n}
open RationalKernelProduct (recover)
open RationalLevelBasis (spec left quotient subst_left subst_quotient unscale)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_right)
open RationalIntegralAdjugate (integral)

def kernel (A p : PTm n) := RationalLevelBasis.basis (adj A p) p p (weight A p)
def coordinates (A p : PTm n) := quotient (adj A p) p p (weight A p)

ipra_subst kernel [RationalLevelBasis.subst_basis,subst_adj,subst_weight]
ipra_subst coordinates [subst_quotient,subst_adj,subst_weight]

theorem factors (ia : Γ ⊢[PRAAx] integerMatrix A p)
    (nz : Γ ⊢[PRAAx] nonzero (determinant A p)) :
    Γ ⊢[PRAAx] integerRect (coordinates A p) p p ⋏
      matEq (matMul A (coordinates A p) p p p) (kernel A p) p p := by
  have h := spec (M := weight A p) (integral ia nz) nz (le_refl _)
  have eq := unscale (M := weight A p) nz h.andE₁
  refine .andI h.andE₂ (matEq_trans (matMul_congr_right A p p p (matEq_symm eq)) ?_)
  exact matEq_trans (matEq_symm (matMul_assoc A (ratInv A p) (kernel A p) p p p p))
    (matEq_trans (matMul_congr_left _ p p p (ratInv_mul_right A p nz)) (matMul_id_left _ _ _))

theorem weight_kernel (ia : Γ ⊢[PRAAx] integerMatrix A p)
    (nz : Γ ⊢[PRAAx] nonzero (determinant A p)) :
    Γ ⊢[PRAAx] weight (kernel A p) p ≐ weight A p := by
  have h := (spec (M := weight A p) (integral ia nz) nz (le_refl _)).andE₁
  have rev := recover (M := weight A p) nz h ia (integer_identity p) (RationalIntegralAdjugate.left ia nz)
  have f := factors ia nz
  have ik := h.andE₂.andE₁
  exact le_antisymm (weight_le ik rev.andE₁ ia nz rev.andE₂)
    (weight_le ia f.andE₁ ik (RationalKernelProduct.regular (M := weight A p) nz h).andE₂ f.andE₂)

#print axioms factors
#print axioms weight_kernel

end LeanProofs.IPRA.Analysis.RationalCosetCode
