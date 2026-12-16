import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalConstraintPair
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSeedIsotropic
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalConstraintStack
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalChartTail

/-! # Reading the stacked constraints from two isotropic frames

Pair the first columns of the seed and its transport against
the ambient metric. The minus signs come from the hyperbolic block. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockMatrices (hcatMat subMat)
open RationalBlockTriangular (matNeg)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricPairing (inverse_image isometry_nonzero)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p h d r J C G F : PTm n}

def isotropicPair (x : Coordinates n) (F p h d r : PTm n) :=
  let Y := x.pulled F p h d r
  hcatMat (matNeg (subMat (x.seed p h d r) zero zero d r) d r)
    (matNeg (subMat Y zero zero d r) d r) d r r

theorem system_pair (x : Coordinates n) (dim : Γ ⊢[PRAAx] d ≐ p+h+(r+r))
    (gram : Γ ⊢[PRAAx] matEq (metricGram (model J C p h r) (x.chart p h d r) (p+h+(r+r)) d) G d d)
    (nzG : Γ ⊢[PRAAx] nonzero (determinant G d))
    (iso : Γ ⊢[PRAAx] matEq (metricGram G F d d) G d d) :
    let z := x.compose F p h d r
    Γ ⊢[PRAAx] matEq (x.system z r r d)
      (matMul (transpose (x.isotropicPair F p h d r) d (r+r)) G (r+r) d d) (r+r) d := by
  intro z
  let Y := x.pulled F p h d r
  have seed := x.seed_rows dim (x.chart_nonzero dim gram nzG)
  have map := inverse_image (x.seed p h d r) (r+h) (isometry_nonzero nzG iso)
  have dual := matEq_trans (matMul_assoc x.dual F Y r d d (r+h))
    (matEq_trans (matMul_congr_right x.dual r d (r+h) map) seed.andE₂)
  ipra_rcases x.isotropic_rows seed.andE₁ seed.andE₂ as ⟨p₁,n₁,k₁,d₁⟩
  ipra_rcases z.isotropic_rows (x.frame_compose seed.andE₁ map) dual as ⟨p₂,n₂,k₂,d₂⟩
  exact x.constraint_stack z (x.constraint_pair (x.of_model gram) p₁ n₁ k₁ d₁)
    (z.constraint_pair (z.of_model (x.compose_gram gram iso)) p₂ n₂ k₂ d₂)

#print axioms system_pair

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
