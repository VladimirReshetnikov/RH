import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceBorder

/-! # Nonsingularity of a trace form with a scalar border -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockMatrices (blockDiagMat determinant_blockDiag)
open RationalDivision (positive_nonzero)
open RationalLocalInversion (scaleMat determinant_scaleMat)
open RationalPrimeValuation (nonzero nonzero_multiply nonzero_power)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (blockMetric determinant_blockMetric_nonzero)
open RationalRepresentationOrder (positive_natCode_of_pos)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T N h : PTm n}

theorem scaled_nonzero (hn : Γ ⊢[PRAAx] le one N)
    (nz : Γ ⊢[PRAAx] nonzero (determinant T h)) :
    Γ ⊢[PRAAx] nonzero (determinant (scaleMat (natCode N) T h h) h) := by
  have scalar := positive_nonzero (positive_natCode_of_pos hn)
  exact nonzero_of_rationalEq (nonzero_multiply (nonzero_power h scalar) nz)
    (determinant_scaleMat _ T h)

theorem trace_border_nonzero (g : PTm n) (hn : Γ ⊢[PRAAx] le one N)
    (nz : Γ ⊢[PRAAx] nonzero (determinant T h)) :
    Γ ⊢[PRAAx] nonzero (determinant
      (blockDiagMat (blockMetric T g h) (scaleMat (natCode N) T h h) (g*h) h) (g*h+h)) :=
  nonzero_of_rationalEq
    (nonzero_multiply (determinant_blockMetric_nonzero g nz) (scaled_nonzero hn nz))
    (determinant_blockDiag _ _ (g*h) h)

#print axioms scaled_nonzero
#print axioms trace_border_nonzero

end LeanProofs.IPRA.Analysis.RationalMetricGraph
