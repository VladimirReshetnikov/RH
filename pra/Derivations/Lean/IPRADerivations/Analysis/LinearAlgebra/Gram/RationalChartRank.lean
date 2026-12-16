import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphModel
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphRelation
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIsometricTransport
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange

/-! # Nonsingular charts and their compositions with ambient isometries -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open RationalBlockTriangular (matMul_vcat_left matEq_vcatMat)
open RationalLiftChainExchange (metricGram_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalMetricPairing (isometry_nonzero pairing_isometry)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {J C G F p h d r : PTm n}

theorem chart_nonzero (x : Coordinates n) (dim : Γ ⊢[PRAAx] d ≐ p+h+(r+r))
    (gram : Γ ⊢[PRAAx] matEq (metricGram (model J C p h r) (x.chart p h d r) (p+h+(r+r)) d) G d d)
    (nzG : Γ ⊢[PRAAx] nonzero (determinant G d)) :
    Γ ⊢[PRAAx] nonzero (determinant (x.chart p h d r) d) := by
  ipra_rw [← dim] at gram using [subst_matEq,subst_metricGram]
  exact isometry_nonzero nzG gram

theorem chart_compose (x : Coordinates n) (F p h d r : PTm n) :
    Γ ⊢[PRAAx] matEq ((x.compose F p h d r).chart p h d r)
      (matMul (x.chart p h d r) F (p+h+(r+r)) d d) (p+h+(r+r)) d :=
  matEq_symm (matEq_trans (matMul_vcat_left _ _ F (p+h) (r+r) d d)
    (matEq_vcatMat (matMul_vcat_left x.pos x.negPart F p h d d)
      (matMul_vcat_left x.constraint x.dual F r r d d)))

theorem compose_gram (x : Coordinates n)
    (gram : Γ ⊢[PRAAx] matEq (metricGram (model J C p h r) (x.chart p h d r) (p+h+(r+r)) d) G d d)
    (iso : Γ ⊢[PRAAx] matEq (metricGram G F d d) G d d) :
    Γ ⊢[PRAAx] matEq (metricGram (model J C p h r) ((x.compose F p h d r).chart p h d r)
      (p+h+(r+r)) d) G d d := by
  let m := p+h+(r+r)
  refine matEq_trans (metricGram_congr_matEq (matEq_refl _ m m) (x.chart_compose F p h d r)) ?_
  exact matEq_trans (matEq_symm (pairing_isometry _ G _ F F m d d gram)) iso

theorem compose_nonzero (x : Coordinates n) (dim : Γ ⊢[PRAAx] d ≐ p+h+(r+r))
    (gram : Γ ⊢[PRAAx] matEq (metricGram (model J C p h r) (x.chart p h d r) (p+h+(r+r)) d) G d d)
    (nzG : Γ ⊢[PRAAx] nonzero (determinant G d))
    (iso : Γ ⊢[PRAAx] matEq (metricGram G F d d) G d d) :
    Γ ⊢[PRAAx] nonzero (determinant ((x.compose F p h d r).chart p h d r) d) :=
  (x.compose F p h d r).chart_nonzero dim (x.compose_gram gram iso) nzG

#print axioms chart_nonzero
#print axioms compose_nonzero

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
