import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceConstraintWeight
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalChartSection
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelCoordinates

/-! # The inverse chart gives the same seed after weighting the constraints -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open RationalBlockMatrices (vcatMat blockDiagMat)
open RationalBlockPartitions (upper)
open RationalBlockTriangular (zeroMat matEq_vcatMat matMul_blockDiag_vcat matMul_zero_right)
open RationalKernelProduct (cancel_left)
open RationalLocalSmith (nonzero_multiply_iff)
open RationalMatrixAlgebra
open RationalMetricPairing (inverse_image)
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T h t d p : PTm n}

def rowWeight (W p h r : PTm n) :=
  blockDiagMat (identityMat (p+h)) (blockDiagMat W (identityMat r) r r) (p+h) (r+r)

theorem weight_rows (W A B C p h r m : PTm n) :
    let b := p+h
    let a := r+r
    Γ ⊢[PRAAx] matEq
      (matMul (rowWeight W p h r) (vcatMat A (vcatMat B C r r m) b a m) (b+a) (b+a) m)
      (vcatMat A (vcatMat (matMul W B r r m) C r r m) b a m) (b+a) m := by
  intro b a
  refine matEq_trans (matMul_blockDiag_vcat _ _ _ _ b a m) (matEq_vcatMat (matMul_id_left _ b m) ?_)
  exact matEq_trans (matMul_blockDiag_vcat _ _ B C r r m)
    (matEq_vcatMat (matEq_refl _ r m) (matMul_id_left C r m))

theorem weighted_seed (x : Coordinates n) (dim : Γ ⊢[PRAAx] d ≐ p+h+(t*h+t*h)) :
    let r := t*h
    let y := x.weighted T t h d
    (Γ ⊢[PRAAx] nonzero (determinant (y.chart p h d r) d)) →
    (Γ ⊢[PRAAx] nonzero (determinant (x.chart p h d r) d) ⋏
      matEq (y.seed p h d r) (x.seed p h d r) d (r+h)) := by
  intro r y nz
  let W := blockMetric T t h
  let U := rowWeight W p h r
  let X := x.chart p h d r
  let A := vcatMat x.pos x.negPart p h d
  let B := vcatMat (zeroMat p (r+h)) (reader r h) p h (r+h)
  let D := vcatMat B (vcatMat (zeroMat r (r+h)) (upper r h) r r (r+h)) (p+h) (r+r) (r+h)
  have raw := weight_rows (Γ := Γ) W A x.constraint x.dual p h (t*h) d
  ipra_rw [← dim] at raw using [subst_matEq,subst_matMul]
  have eq : Γ ⊢[PRAAx] matEq (matMul U X d d d) (y.chart p h d r) d d := raw
  have prod := nonzero_of_rationalEq nz (determinant_congr_matEq _ _ d eq)
  have old := ((nonzero_multiply_iff _ _).iffMp
    (nonzero_of_rationalEq prod (RationalDivision.rationalEq_symm (determinant_matMul U X d)))).andE₂
  have target := matEq_trans (weight_rows (Γ := Γ) W B (zeroMat r (r+h)) (upper r h) p h (t*h) (r+h))
    (matEq_vcatMat (matEq_refl _ _ _) (matEq_vcatMat (matMul_zero_right _ _ _ _) (matEq_refl _ _ _)))
  ipra_rw [← dim] at target using [subst_matEq,subst_matMul]
  refine .andI old (cancel_left nz (matEq_trans (inverse_image D (r+h) nz) (matEq_symm ?_)))
  refine matEq_trans (matMul_congr_left _ d d (r+h) (matEq_symm eq)) ?_
  exact matEq_trans (matMul_assoc U X _ d d d (r+h))
    (matEq_trans (matMul_congr_right U d d (r+h) (inverse_image D (r+h) old)) target)

theorem weighted_pulled (x : Coordinates n) (F : PTm n) (dim : Γ ⊢[PRAAx] d ≐ p+h+(t*h+t*h)) :
    let r := t*h
    let y := x.weighted T t h d
    (Γ ⊢[PRAAx] nonzero (determinant (y.chart p h d r) d)) →
    (Γ ⊢[PRAAx] matEq (y.pulled F p h d r) (x.pulled F p h d r) d (r+h)) := by
  intro r y nz
  exact matMul_congr_right (ratInv F d) d d (r+h) (x.weighted_seed dim nz).andE₂

#print axioms weighted_seed
#print axioms weighted_pulled

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
