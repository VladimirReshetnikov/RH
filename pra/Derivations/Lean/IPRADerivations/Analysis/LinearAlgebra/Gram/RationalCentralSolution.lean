import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSkewSystem
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSkewTransfer
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCentralTransport
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCentralGram

/-! # Solve the central orbit equation for two frames with equal Gram matrices -/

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

theorem central_solution (T W s : PTm n)
    (ip : Γ ⊢[PRAAx] integerRect P p r) (ix : Γ ⊢[PRAAx] integerRect X p r)
    (ia : Γ ⊢[PRAAx] integerRect A r p) (id' : Γ ⊢[PRAAx] integerRect D p p)
    (hm : Γ ⊢[PRAAx] le one M) (nz : Γ ⊢[PRAAx] nonzero (determinant K r))
    (act : Γ ⊢[PRAAx] matEq (matMul D P p p r) (matMul P K p r r) p r)
    (solve : Γ ⊢[PRAAx] matEq (matMul (matMul X A p r p) P p p r) (matMul X K p r r) p r)
    (forms : Γ ⊢[PRAAx] matEq (form G R B P p b r) (form G S B P p b r) r r)
    (diff : Γ ⊢[PRAAx] matEq (matSub R S p r)
      (scaleMat (natCode M) (weighted D X K p r) p r) p r) :
    let C := solution P X A D p r
    Γ ⊢[PRAAx] centreFixed G C M T W p b s ⋏ carries C M R S B P p b r := by
  have h := of_weighted hm nz act diff (skew_difference forms)
  have c := solve_integral ip ix ia id' h act solve
  exact .andI (centre_fixed G M T W b s c.andE₁ c.andE₂.andE₁)
    (centre_carries B b diff c.andE₂.andE₂)

#print axioms central_solution

end LeanProofs.IPRA.Analysis.RationalSplitColumn
