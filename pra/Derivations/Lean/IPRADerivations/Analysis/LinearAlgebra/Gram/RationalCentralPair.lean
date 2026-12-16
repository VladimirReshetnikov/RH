import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCentralAlternatives

/-! # Realize a central move in either rank case with a common adjugate -/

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

theorem central_pair (T W s : PTm n)
    (ip : Γ ⊢[PRAAx] integerRect P r r) (ix : Γ ⊢[PRAAx] integerRect X r r)
    (ia : Γ ⊢[PRAAx] integerRect A r r) (ik : Γ ⊢[PRAAx] integerRect K r r)
    (hm : Γ ⊢[PRAAx] le one M) (nz : Γ ⊢[PRAAx] nonzero (determinant K r))
    (hp : Γ ⊢[PRAAx] matEq (matMul K P r r r) (matMul P K r r r) r r)
    (left : Γ ⊢[PRAAx] matEq (matMul A Y r r r) K r r)
    (right : Γ ⊢[PRAAx] matEq (matMul Y A r r r) K r r)
    (rows : Γ ⊢[PRAAx] agreeTop Y P j r)
    (cases : Γ ⊢[PRAAx] sharedOrTop R S A Y P E r j)
    (forms : Γ ⊢[PRAAx] matEq (form G R B P r b r) (form G S B P r b r) r r)
    (diff : Γ ⊢[PRAAx] matEq (matSub R S r r)
      (scaleMat (natCode M) (weighted K X K r r) r r) r r) :
    let C := solution P X A K r r
    Γ ⊢[PRAAx] centreFixed G C M T W r b s ⋏ carries C M R S B P r b r := by
  have eq := adjugate_product nz hp left right rows cases (skew_difference forms)
  have solve := RationalSkew.recover hm nz (adjugate_commutes left right) hp diff eq
  exact central_solution T W s ip ix ia ik hm nz hp solve forms diff

#print axioms central_pair

end LeanProofs.IPRA.Analysis.RationalSplitColumn
