import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceBorder

/-! # Nonsingularity of a trace form with a scalar border -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockMatrices (blockDiagMat determinant_blockDiag)
open RationalDivision (positive_nonzero)
open RationalLocalInversion (scaleMat determinant_scaleMat)
open RationalLocalSmith (nonzero_multiply_iff)
open RationalPrimeValuation (nonzero value_power)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (blockMetric determinant_blockMetric)
open private positive_natCode_of_pos from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities

variable {n : ℕ} {Γ : List (Fm PTm n)} {T N h : PTm n}

theorem scaled_nonzero (hn : Γ ⊢[PRAAx] le one N)
    (nz : Γ ⊢[PRAAx] nonzero (determinant T h)) :
    Γ ⊢[PRAAx] nonzero (determinant (scaleMat (natCode N) T h h) h) := by
  have scalar := positive_nonzero (positive_natCode_of_pos N hn)
  have power := (value_power two (natCode N) h prime_two scalar).andE₁
  exact nonzero_of_rationalEq ((nonzero_multiply_iff _ _).iffMpr (.andI power nz))
    (determinant_scaleMat _ T h)

theorem trace_border_nonzero (g : PTm n) (hn : Γ ⊢[PRAAx] le one N)
    (nz : Γ ⊢[PRAAx] nonzero (determinant T h)) :
    Γ ⊢[PRAAx] nonzero (determinant
      (blockDiagMat (blockMetric T g h) (scaleMat (natCode N) T h h) (g*h) h) (g*h+h)) := by
  have top := nonzero_of_rationalEq (value_power two _ g prime_two nz).andE₁ (determinant_blockMetric T g h)
  exact nonzero_of_rationalEq ((nonzero_multiply_iff _ _).iffMpr (.andI top (scaled_nonzero hn nz)))
    (determinant_blockDiag _ _ (g*h) h)

#print axioms scaled_nonzero
#print axioms trace_border_nonzero

end LeanProofs.IPRA.Analysis.RationalMetricGraph
