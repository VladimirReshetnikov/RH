import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSlice

/-! # Obtain integral lift columns directly from the nonsingular frame product -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceLift

open_ipra
open RationalBlockMatrices (blockDiagMat)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem chart_columns {l : TraceLift n} {z : FrameModel n} {J C g u h N B w cap : PTm n}
    (hn : Γ ⊢[PRAAx] le one N)
    (width : Γ ⊢[PRAAx] l.m+l.k ≐ u*h)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (blockDiagMat J C (g*h) h) (g*h+h)))
    (ok : Γ ⊢[PRAAx] z.checksAt B J C (g*h) h (u*h) w N cap) :
    Γ ⊢[PRAAx] (l.fromChart z g u h).columns ((g+one)*h) := by
  dsimp only [FrameModel.checksAt] at ok
  ipra_rcases ok as ⟨dim,_,ng,_,iso,gram,_,_,_,prod,top,bot⟩
  have basis := z.chart.frame_index hn dim ng iso nz gram prod top bot
  have rows : Γ ⊢[PRAAx] (z.blocks+z.blocks)*h ≐ z.blocks*h+z.blocks*h := by ipra_ring
  have cols : Γ ⊢[PRAAx] (g+one)*h ≐ g*h+h := by ipra_ring
  exact slice_columns (P := z.projected (g*h) h (u*h)) width rows cols basis.andE₁ basis.andE₂.andE₁

#print axioms chart_columns

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceLift
