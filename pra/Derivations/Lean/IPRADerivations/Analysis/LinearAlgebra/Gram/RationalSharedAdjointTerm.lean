import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSignedAdjoint
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSharedFrameTerm
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalWeightedSwap
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePowerForm
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalProductPairing

/-! # A shared last block kills the full product term

The two frames give products related by the signed weight. Transfer
the reversed product equation to the trace adjoint on just the
shared columns. The corner factors ignore the sign change. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open PairedDiscriminants.TracePair (term_of_kernel frameTerm)
open RationalBlockMatrices (vcatMat)
open RationalBlockPartitions (bot)
open RationalBlockTriangular (matNeg zeroMat)
open RationalBorderMetric (pairRows)
open RationalBorderScale (border)
open RationalCoupled (corner_columns coupled_zero)
open RationalDeterminantPrimeIntegral (integerMatrix determinant_denominator_one)
open RationalLocalOptimalCarry (transpose_matMul)
open RationalMatrixAlgebra
open RationalMetricPairing (swap_transpose)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalStarAlgebraTraceForm (starAdjoint blockMetric blockMetric_mul_starAdjoint)
open RationalSymmetricFactorization (symmetric)
open private abs_integer from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalUnimodularGram

variable {n : ℕ} {Γ : List (Fm PTm n)} {J T F B p h d N s U V Z : PTm n}

theorem shared_adjoint_term (x y : Coordinates n)
    (sj : Γ ⊢[PRAAx] symmetric J d)
    (hh : Γ ⊢[PRAAx] le one h)
    (st : Γ ⊢[PRAAx] symmetric T h)
    (it : Γ ⊢[PRAAx] integerMatrix T h)
    (nt : Γ ⊢[PRAAx] nonzero (determinant T h)) :
    let r := s*h
    let b := r+h
    let D := pairingWeight T s h
    let M := x.products B N h r d
    (Γ ⊢[PRAAx] x.frame F p h r d) →
    (Γ ⊢[PRAAx] y.frame B p h r d) →
    (Γ ⊢[PRAAx] matEq (matMul D (x.productRows N h r d) b b d) (pairRows J F d b) b d) →
    (Γ ⊢[PRAAx] matEq (matMul D (y.productRows N h r d) b b d) (pairRows J B d b) b d) →
    (Γ ⊢[PRAAx] matEq (matMul B (vcatMat U (identityMat h) r h h) d b h)
      (matMul F (vcatMat V Z r h h) d b h) d h) →
    (Γ ⊢[PRAAx] frameTerm M (starAdjoint T M (s+one) (s+one) h) N s h ≐ zero) := by
  intro r b D M fr back first second last
  let C := matNeg (border N h) h h
  have swap := swap_transpose sj (x.product_pairing B first) (y.product_pairing F second)
  have move := matEq_trans (matMul_congr_right (transpose M b b) b b b
    (matEq_symm (weight_transpose s st)))
    (matEq_trans (matEq_symm (transpose_matMul D M b b b)) (matEq_symm swap))
  have dim : Γ ⊢[PRAAx] (s+one)*h ≐ s*h+h := by ipra_ring
  have nz : Γ ⊢[PRAAx] nonzero (determinant (blockMetric T (s+one) h) b) := by
    unfold b r
    ipra_rw [←dim] using [subst_nonzero,subst_determinant]
    exact blockMetric_nonzero nt (abs_integer _ (determinant_denominator_one _ _ it))
  have adj := blockMetric_mul_starAdjoint T M (s+one) (s+one) h nt
  ipra_rw [dim] at adj using [subst_matEq,subst_matMul,subst_transpose]
  have l := x.shared_product N fr last
  have q := signed_action nz adj move (y.shared_product N back (matEq_symm last))
  apply term_of_kernel
  exact coupled_zero hh (bot U (identityMat h) r h h)
    (matEq_trans l (matEq_symm (corner_columns C (matNeg V r h) Z r h)))
    (matEq_trans (corner_columns C U (identityMat h) r h) (matEq_symm q))

#print axioms shared_adjoint_term

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
