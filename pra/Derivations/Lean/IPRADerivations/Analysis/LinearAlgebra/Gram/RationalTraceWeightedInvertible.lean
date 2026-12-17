import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceWeightedSeed
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTransportIsotropic

/-! # One nonzero frame product suffices for both charts -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open RationalBlockMatrices (blockDiagMat determinant_blockDiag_id_right)
open RationalBlockTriangular (matMul_blockDiag_vcat matEq_vcatMat matNeg_congr_matEq matEq_hcatMat)
open RationalDivision (rationalEq_refl)
open RationalLocalInversion (scaleMat_congr_matEq)
open RationalLocalLattice (matEq_subMat_zero)
open RationalLocalSmith (nonzero_multiply_iff)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero value_power)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (blockMetric determinant_blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T t p h d Y Z N : PTm n}

theorem weight_products (y : Coordinates n) (N T : PTm n)
    (eq : Γ ⊢[PRAAx] matEq Y Z d (t*h+h)) :
    let r := t*h
    let q := r+h
    let W := blockMetric T t h
    let M := (y.weighted T t h d).products Y N h r d
    Γ ⊢[PRAAx] matEq M
      (matMul (blockDiagMat W (identityMat h) r h) (y.products Z N h r d) q q q) q q := by
  intro r q W M
  refine matEq_trans (matEq_vcatMat ?_ ?_) (matEq_symm (matMul_blockDiag_vcat W _ _ _ r h q))
  · exact matEq_trans (matMul_assoc W y.constraint Y r r d q)
      (matMul_congr_right W r r q (matMul_congr_right y.constraint r d q eq))
  exact matEq_trans (matNeg_congr_matEq (scaleMat_congr_matEq (rationalEq_refl _)
    (matMul_congr_right y.negPart h d q eq))) (matEq_symm (matMul_id_left _ h q))

theorem weighted_invertible (y : Coordinates n) (F : PTm n)
    (dim : Γ ⊢[PRAAx] d ≐ p+h+(t*h+t*h))
    (nt : Γ ⊢[PRAAx] nonzero (determinant T h)) :
    let r := t*h
    let x := y.weighted T t h d
    let M (z : Coordinates n) := z.products (z.pulled F p h d r) N h r d
    (Γ ⊢[PRAAx] nonzero (determinant (x.chart p h d r) d)) →
    (Γ ⊢[PRAAx] nonzero (determinant (M y) (r+h))) →
    (Γ ⊢[PRAAx] nonzero (determinant (M x) (r+h))) := by
  intro r x M nz prod
  let W := blockMetric T t h
  let U := blockDiagMat W (identityMat h) r h
  have nw := nonzero_of_rationalEq (value_power two _ t prime_two nt).andE₁
    (determinant_blockMetric T t h)
  have nu := nonzero_of_rationalEq nw (determinant_blockDiag_id_right W r h)
  have pair := nonzero_of_rationalEq ((nonzero_multiply_iff _ _).iffMpr (.andI nu prod))
    (determinant_matMul U (M y) (r+h))
  have eq := y.weight_products N T (y.weighted_pulled F dim nz)
  exact nonzero_of_rationalEq pair (determinant_congr_matEq _ _ (r+h) eq)

theorem weighted_pair (y : Coordinates n) (F : PTm n)
    (dim : Γ ⊢[PRAAx] d ≐ p+h+(t*h+t*h)) :
    let r := t*h
    let x := y.weighted T t h d
    (Γ ⊢[PRAAx] nonzero (determinant (x.chart p h d r) d)) →
    (Γ ⊢[PRAAx] matEq (x.isotropicPair F p h d r) (y.isotropicPair F p h d r) d (r+r)) := by
  intro r x nz
  have cols := le_add_right (Γ := Γ) r h
  exact matEq_hcatMat
    (matNeg_congr_matEq (matEq_subMat_zero (le_refl d) cols (y.weighted_seed dim nz).andE₂))
    (matNeg_congr_matEq (matEq_subMat_zero (le_refl d) cols (y.weighted_pulled F dim nz)))

#print axioms weighted_pair
#print axioms weight_products
#print axioms weighted_invertible

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
