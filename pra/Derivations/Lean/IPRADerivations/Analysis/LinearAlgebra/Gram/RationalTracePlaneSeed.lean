import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceFixedPlane
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceWeightedSeed
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralProduct

/-! # The seed of the distinguished plane chart is a fixed integral matrix

Both the plane change and the weight on the constraints fix the
inclusions of the dual and negative coordinates. Consequently the
inverse chart selects the original columns, even for a rational chart.
-/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open RationalBlockMatrices (vcatMat subst_vcatMat blockDiagMat)
open RationalBlockPartitions (upper lower)
open RationalBlockTriangular (zeroMat matEq_vcatMat matMul_blockDiag_vcat matMul_zero_right)
open RationalIntegralBlocks (integerRect integer_hcat integer_vcat integer_identity integer_zero)
open RationalKernelProduct (cancel_left)
open RationalMatrixAlgebra
open RationalMetricGraph (Coordinates)
open RationalMetricPairing (inverse_image)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T P N k t h d p g : PTm n}

def inclusions (p h r : PTm n) :=
  let w := r+h
  vcatMat (vcatMat (zeroMat p w) (lower r h) p h w)
    (vcatMat (zeroMat r w) (upper r h) r r w) (p+h) (r+r) w

theorem inclusions_integral (p h r : PTm n) :
    Γ ⊢[PRAAx] integerRect (inclusions p h r) (p+h+(r+r)) (r+h) :=
  integer_vcat (integer_vcat (integer_zero p (r+h)) (integer_hcat (integer_zero h r) (integer_identity h)))
    (integer_vcat (integer_zero r (r+h)) (integer_hcat (integer_identity r) (integer_zero r h)))

theorem fixes_inclusions (P N W r : PTm n) (rank : Γ ⊢[PRAAx] p ≐ k+h) :
    let b := p+h
    let a := r+r
    let M := blockDiagMat (middleChange P N k h) (blockDiagMat W (identityMat r) r r) b a
    let S := inclusions p h r
    Γ ⊢[PRAAx] matEq (matMul M S (b+a) (b+a) (r+h)) S (b+a) (r+h) := by
  intro b a M S
  refine matEq_trans (matMul_blockDiag_vcat _ _ _ _ b a (r+h))
    (matEq_vcatMat (middle_fixes P N (lower r h) (r+h) rank) ?_)
  exact matEq_trans (matMul_blockDiag_vcat W _ _ _ r r (r+h))
    (matEq_vcatMat (matMul_zero_right _ _ _ _) (matMul_id_left _ _ _))

theorem weighted_fixes (P N T : PTm n) (rank : Γ ⊢[PRAAx] p ≐ k+h)
    (dim : Γ ⊢[PRAAx] d ≐ p+h+(t*h+t*h)) :
    let r := t*h
    let A := middleChange P N k h
    let x := (rows A p h r).weighted T t h d
    let S := inclusions p h r
    Γ ⊢[PRAAx] matEq (matMul (x.chart p h d r) S d d (r+h)) S d (r+h) := by
  dsimp only [Coordinates.chart,Coordinates.weighted]
  ipra_rw [dim] using [subst_matEq,subst_matMul,subst_vcatMat]
  exact matEq_trans (matMul_congr_left _ _ _ _ (weighted_rows _ T p t h))
    (fixes_inclusions P N (blockMetric T t h) (t*h) rank)

theorem plane_seed (pos : Γ ⊢[PRAAx] le one g) (dim : Γ ⊢[PRAAx] d ≐ g*h+h+(t*h+t*h)) :
    let r := t*h
    let x := coordinates P N g t h
    let y := x.weighted T t h d
    (Γ ⊢[PRAAx] nonzero (determinant (y.chart (g*h) h d r) d)) →
    (Γ ⊢[PRAAx] matEq (x.seed (g*h) h d r) (inclusions (g*h) h r) d (r+h)) := by
  intro r x y nz
  have rank : Γ ⊢[PRAAx] g ≐ monus g one+one := (eq_add_of_le pos).eqTrans (add_comm _ _)
  have width : Γ ⊢[PRAAx] g*h ≐ monus g one*h+h := (congrMul rank (.eqRefl h)).eqTrans (by ipra_ring)
  refine matEq_trans (matEq_symm (x.weighted_seed dim nz).andE₂) (cancel_left nz ?_)
  exact matEq_trans (inverse_image (inclusions (g*h) h r) (r+h) nz)
    (matEq_symm (weighted_fixes P N T width dim))

#print axioms inclusions_integral
#print axioms plane_seed

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
