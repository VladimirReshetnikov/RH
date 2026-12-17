import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceFrameRows
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceBorderPositive
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalStackInclusion
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelCoordinates

/-! # Adjoint action for two weights differing on the last summand

If the adjoint for diag(H,−T) sends [V; Z] to [0; W], then the adjoint
for diag(H,T) sends [−V; Z] to [0; W]. This keeps the last coordinates
unchanged in a coupled determinant. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockMatrices (vcatMat)
open RationalBlockTriangular (zeroMat matNeg matNeg_congr_matEq matAdd_neg_cancel
  matAdd_zero_left matEq_vcatMat matMul_blockDiag_vcat transpose_blockDiagMat matEq_blockDiagMat)
open RationalCongruenceStack (neg_vcat)
open RationalKernelProduct (cancel_left)
open RationalLocalDefect (matEq_eq_matNeg_of_matAdd_zero)
open RationalLocalExceptional (matMul_neg_left matMul_neg_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (transpose_matNeg)
open RationalPositiveDefiniteInverse (symmetric_to_matEq_transpose)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (blockMetric)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T s h m M R P V Z W : PTm n}

theorem weight_transpose (s : PTm n) (st : Γ ⊢[PRAAx] symmetric T h) :
    let D := pairingWeight T s h
    let b := s*h+h
    Γ ⊢[PRAAx] matEq (transpose D b b) D b b :=
  matEq_trans (transpose_blockDiagMat _ _ _ _)
    (matEq_blockDiagMat (symmetric_to_matEq_transpose (trace_symmetric s st))
      (matEq_trans (transpose_matNeg T h h) (matNeg_congr_matEq (symmetric_to_matEq_transpose st))))

theorem signed_columns (T V Z s h m : PTm n) :
    let r := s*h
    let b := r+h
    Γ ⊢[PRAAx] matEq
      (matMul (blockMetric T (s+one) h) (vcatMat (matNeg V r m) Z r h m) b b m)
      (matNeg (matMul (pairingWeight T s h) (vcatMat V Z r h m) b b m) b m) b m := by
  intro r b
  have low := matEq_trans (matEq_eq_matNeg_of_matAdd_zero
    (matAdd_neg_cancel (Γ := Γ) (matMul T Z h h m) h m))
    (matNeg_congr_matEq (matEq_symm (matMul_neg_left T Z h h m)))
  refine matEq_trans (matMul_congr_left _ _ _ _ (trace_split T s h)) ?_
  refine matEq_trans (matMul_blockDiag_vcat _ _ _ _ r h m) ?_
  refine matEq_trans (matEq_vcatMat (matMul_neg_right _ V r r m) low) ?_
  exact matEq_trans (matEq_symm (neg_vcat _ _ r h m))
    (matNeg_congr_matEq (matEq_symm (matMul_blockDiag_vcat _ _ V Z r h m)))

theorem signed_action :
    let r := s*h
    let b := r+h
    let H := blockMetric T (s+one) h
    let D := pairingWeight T s h
    (Γ ⊢[PRAAx] nonzero (determinant H b)) →
    (Γ ⊢[PRAAx] matEq (matMul H P b b b) (matMul M H b b b) b b) →
    (Γ ⊢[PRAAx] matEq (matMul M D b b b) (matMul D R b b b) b b) →
    (Γ ⊢[PRAAx] matEq (matMul R (vcatMat V Z r h m) b b m)
      (vcatMat (zeroMat r m) W r h m) b m) →
    (Γ ⊢[PRAAx] matEq (matMul P (vcatMat (matNeg V r m) Z r h m) b b m)
      (vcatMat (zeroMat r m) W r h m) b m) := by
  intro r b H D nz pos neg action
  let X := vcatMat V Z r h m
  let Y := vcatMat (matNeg V r m) Z r h m
  have step := matEq_trans (matEq_symm (matMul_assoc M D X b b b m))
    (matEq_trans (matMul_congr_left X b b m neg) (matEq_trans (matMul_assoc D R X b b b m)
      (matMul_congr_right D b b m action)))
  have z := matEq_eq_matNeg_of_matAdd_zero (matAdd_zero_left (Γ := Γ) (zeroMat r m) r m)
  apply cancel_left nz
  refine matEq_trans (matEq_symm (matMul_assoc H P Y b b b m)) ?_
  refine matEq_trans (matMul_congr_left Y _ _ _ pos) (matEq_trans (matMul_assoc M H Y b b b m) ?_)
  refine matEq_trans (matMul_congr_right M b b m (signed_columns T V Z s h m)) ?_
  refine matEq_trans (matMul_neg_right _ _ _ _ _) (matEq_trans (matNeg_congr_matEq step) ?_)
  exact matEq_symm (matEq_trans (matMul_congr_right H b b m (matEq_vcatMat z (matEq_refl W h m)))
    (signed_columns T _ W s h m))

#print axioms weight_transpose
#print axioms signed_columns
#print axioms signed_action

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
