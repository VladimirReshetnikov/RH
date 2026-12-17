import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceWeightedEstimate
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameCoordinateIndex

/-! # Full rank of the two original isotropic blocks

Invertibility of the product matrix makes the stacked target rows
independent. The constraint rows are the metric transpose of the
isotropic pair, so both blocks together have full column rank.
This argument needs no integrality assumption. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open RationalIntegralProjection (rank)
open RationalLocalOptimalCarry (transpose_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricPairing (isometry_nonzero)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p h d r t J C G F N B T : PTm n}

theorem pair_rank (x : Coordinates n)
    (dim : Γ ⊢[PRAAx] d ≐ p+h+(r+r))
    (nzG : Γ ⊢[PRAAx] nonzero (determinant G d))
    (iso : Γ ⊢[PRAAx] matEq (metricGram G F d d) G d d)
    (gram : Γ ⊢[PRAAx] matEq (metricGram (model J C p h r) (x.chart p h d r) (p+h+(r+r)) d) G d d)
    (prod : Γ ⊢[PRAAx] nonzero (determinant (x.products (x.pulled F p h d r) N h r d) (r+h)))
    (pair : Γ ⊢[PRAAx] matEq (x.isotropicPair F p h d r) B d (r+r)) :
    Γ ⊢[PRAAx] rank B d (r+r) ≐ r+r := by
  let z := x.compose F p h d r
  have tail := x.pulled_tail dim (x.chart_nonzero dim gram nzG) (isometry_nonzero nzG iso)
  have vol := x.chart_volume z dim (x.compose_nonzero dim gram nzG iso) tail.andE₁ tail.andE₂ prod
  have size := dim.eqTrans (add_comm (p+h) (r+r))
  ipra_rcases lift_basis size vol.andE₁ as ⟨_,ker,unit⟩
  have nz := (lift_rank size vol.andE₁ ker unit).andE₁
  have cols := matEq_trans pair (matEq_symm (matMul_id_right B d (r+r)))
  have rows := matEq_trans (x.system_pair dim gram nzG iso)
    (matMul_congr_left G (r+r) d d (transpose_congr_matEq cols))
  exact frame_rank_of_width rows nz (le_refl _)

theorem weighted_pair_rank (y : Coordinates n)
    (dim : Γ ⊢[PRAAx] d ≐ p+h+(t*h+t*h))
    (nzG : Γ ⊢[PRAAx] nonzero (determinant G d))
    (iso : Γ ⊢[PRAAx] matEq (metricGram G F d d) G d d)
    (nt : Γ ⊢[PRAAx] nonzero (determinant T h)) :
    let r := t*h
    let x := y.weighted T t h d
    (Γ ⊢[PRAAx] matEq (metricGram (model J C p h r) (x.chart p h d r) (p+h+(r+r)) d) G d d) →
    (Γ ⊢[PRAAx] nonzero (determinant (y.products (y.pulled F p h d r) N h r d) (r+h))) →
    (Γ ⊢[PRAAx] matEq (y.isotropicPair F p h d r) B d (r+r)) →
    (Γ ⊢[PRAAx] rank B d (r+r) ≐ r+r) := by
  intro r x gram prod pair
  have nz := x.chart_nonzero dim gram nzG
  exact x.pair_rank dim nzG iso gram (y.weighted_invertible F dim nt nz prod)
    (matEq_trans (y.weighted_pair F dim nz) pair)

#print axioms pair_rank
#print axioms weighted_pair_rank

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
