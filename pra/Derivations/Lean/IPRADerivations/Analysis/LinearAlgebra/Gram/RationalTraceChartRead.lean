import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceProgramAction
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalChartOrder

/-! # Transport the trace tests and action to the selected matrix and scalars -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram

open_ipra

open GaussianRationalL1 (subst_scalarAbs)
open GaussianRationalSyntheticBounds (subst_natCode)
open RationalArgmin (subst_rationalEq)
open RationalArithmetic (subst_multiply)
open RationalBlockAlgebraDeterminant (subst_isBlockAlgMat subst_blockAlgDetCoords)
open RationalBlockMatrices (subst_hcatMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (subst_metricGram)
open RationalMetricGraph (movingTests inverseLast)
open RationalPositiveDefiniteInverse (subst_ratInv)
open RationalSelectedTests (normIdentity gramNorm subst_blockDiagonal subst_dualRows)
open RationalStarAlgebraTraceForm (subst_algNorm)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : TraceProgram n}
variable {U V N h c c' d d' : PTm n}

theorem read_action (u : Γ ⊢[PRAAx] U ≐ V) (ok : Γ ⊢[PRAAx] p.action N h V) :
    Γ ⊢[PRAAx] p.action N h U := by
  dsimp only [action]
  ipra_rw [u] using [subst_isBlockAlgMat,subst_matEq,subst_metricGram]
  exact ok

theorem read_sizes (p : TraceProgram n) (u : Γ ⊢[PRAAx] U ≐ V)
    (hc : Γ ⊢[PRAAx] c ≐ c') (hd : Γ ⊢[PRAAx] d ≐ d')
    (ok : Γ ⊢[PRAAx] (p.moving V N h).sizes h N c' d') :
    Γ ⊢[PRAAx] (p.moving U N h).sizes h N c d := by
  dsimp only [TracePair.sizes,TracePair.pairing,TracePair.trace,moving,TracePair.moving]
  refine .andI ?_ (.andI ok.andE₂.andE₁ ?_)
  · unfold movingTests inverseLast
    ipra_rw [u] using [subst_blockDiagonal,subst_matMul,subst_dualRows,subst_hcatMat,subst_ratInv]
    exact ok.andE₁
  · dsimp only [normIdentity,gramNorm,movingTests,inverseLast]
    ipra_rw [u,hc,hd] using [subst_rationalEq,subst_multiply,subst_natCode,subst_scalarAbs,
      subst_algNorm,subst_blockAlgDetCoords,subst_matMul,subst_dualRows,subst_hcatMat,subst_ratInv]
    exact ok.andE₂.andE₂

#print axioms read_action
#print axioms read_sizes

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
