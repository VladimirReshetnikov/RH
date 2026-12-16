import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCentralSolution
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCentralDifference
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSkewRecovery
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSkewProjection

/-! # Two ways to recover the adjugate equation

Below full rank the shared columns are the tail. At full rank a
projection selects the isotropic rows and the top difference belongs
to its dual image. Skew symmetry then supplies the missing columns. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalBlockTriangular (matAdd matAdd_comm matAdd_assoc matAdd_congr_matEq
  subst_matAdd)
open RationalLocalOptimalCarry (transpose_matMul transpose_transpose transpose_congr_matEq)
open RationalLocalExceptional (matMul_add_left matMul_add_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matAdd_sub_cancel
  matSub_congr_matEq matMul_sub_right matMul_sub_left transpose_matAdd transpose_matSub
  metricGram subst_metricGram)
open RationalLiftChainExchange (metricGram_right_factor metricGram_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {G H A B C D E F J K R S U V X Y b p t : PTm n}
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_mul_left scaleMat_mul_right)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

variable {M : PTm n}
open RationalBlockTriangular (zeroMat subst_zeroMat matEq_vcatMat matMul_zero_right matMul_zero_left
  matAdd_zero_right)
open RationalMatrixTraceAndProjectors (matSub_zero_right)
open RationalLocalInversion (scaleMat_eq_mul_left)
open RationalMetricPairing (shiftLift subst_shiftLift)

open RationalSkew (skew subst_skew)
open RationalPrimeValuation (nonzero)
open RationalSkew (weighted solution solve_integral of_weighted)
variable {P X' A' D' L T W N s r : PTm n}
variable {j : PTm n}
open RationalPrimeValuation (subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (subst_determinant)

def sharedOrTop (R S A Y P E r j : PTm n) :=
  agreeTail (matMul R A r r r) (matMul S A r r r) r r j ⋎
    (matEq P (matMul E Y r r r) r r ⋏ matEq (matMul E P r r r) P r r ⋏
      matEq (matMul (transpose E r r) (matSub R S r r) r r r) (matSub R S r r) r r)

ipra_subst sharedOrTop [subst_agreeTail,subst_matMul,subst_matEq,subst_transpose,subst_matSub]

theorem adjugate_commutes (left : Γ ⊢[PRAAx] matEq (matMul A Y r r r) K r r)
    (right : Γ ⊢[PRAAx] matEq (matMul Y A r r r) K r r) :
    Γ ⊢[PRAAx] matEq (matMul K A r r r) (matMul A K r r r) r r :=
  matEq_trans (matMul_congr_left A r r r (matEq_symm left))
    (matEq_trans (matMul_assoc A Y A r r r r) (matMul_congr_right A r r r right))

theorem adjugate_product (nz : Γ ⊢[PRAAx] nonzero (determinant K r))
    (hp : Γ ⊢[PRAAx] matEq (matMul K P r r r) (matMul P K r r r) r r)
    (left : Γ ⊢[PRAAx] matEq (matMul A Y r r r) K r r)
    (right : Γ ⊢[PRAAx] matEq (matMul Y A r r r) K r r)
    (rows : Γ ⊢[PRAAx] agreeTop Y P j r)
    (cases : Γ ⊢[PRAAx] sharedOrTop R S A Y P E r j)
    (h : Γ ⊢[PRAAx] skew (RationalSkew.cross P (matSub R S r r) r r) r) :
    let Z := matSub R S r r
    Γ ⊢[PRAAx] matEq (matMul Z (matMul A P r r r) r r r) (matMul Z K r r r) r r := by
  unfold sharedOrTop at cases
  ipra_rcases cases as tail | full with [nz,hp,left,right,rows,h]
  · exact shared_product left rows tail
  · ipra_rcases full as ⟨sel,ep,ex⟩
    refine RationalSkew.project_kernel nz h hp ?_ ep ex
    exact matEq_trans (matMul_congr_left A r r r sel) (matEq_trans (matMul_assoc E Y A r r r r)
      (matMul_congr_right E r r r right))

#print axioms adjugate_product

end LeanProofs.IPRA.Analysis.RationalSplitColumn
