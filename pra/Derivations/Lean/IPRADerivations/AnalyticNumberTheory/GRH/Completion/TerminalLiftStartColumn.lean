import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalEmbeddedColumnEnergy
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftKernel
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIndependentColumns

/-! # Read the initial vector from a column of the short frame

The source program takes a contiguous block of an integral or rational
column. Both the column and its offset may depend on the initial digit
and the observation. The vector width comes from the jet program. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianMatrixEnergy (embedded_segment_le)
open RationalArgmin (rationalLE subst_rationalLE transitive)
open RationalBlockMatrices (subMat subst_subMat)
open RationalIndependentColumns (columnCap column_cap_at)
open RationalMatrixAlgebra (identityMat)
open RationalRowSpanGaussianEmbedding (subst_matrix)
open RationalRowSpanGaussianEmbedding renaming matrix → embedded
open TerminalLiftResidual (norm subst_norm)

variable {n : ℕ} {Γ : List (Fm PTm n)} (s : Program) (Y j a : PTm 2)

def fromColumn : Program :=
  let b := inst2 s.dim zero (var 1)
  {s with source := embedded (subMat Y a j b one) b one}

theorem source_at (l x : PTm n) :
    let b := s.width x zero
    Γ ⊢[PRAAx] inst2 (s.fromColumn Y j a).source l x ≐
      embedded (subMat (inst2 Y l x) (inst2 a l x) (inst2 j l x) b one) b one := by
  dsimp only [fromColumn,width]
  ipra_eval [subst_matrix,subst_subMat,subst_inst2]

theorem source_norm (l x : PTm n) {m k q R : PTm n}
    (short : Γ ⊢[PRAAx] columnCap (identityMat m) (inst2 Y l x) m k q)
    (hj : Γ ⊢[PRAAx] lt (inst2 j l x) k)
    (inside : Γ ⊢[PRAAx] le (inst2 a l x+s.width x zero) m)
    (cap : Γ ⊢[PRAAx] rationalLE q R) :
    let P := s.fromColumn Y j a
    Γ ⊢[PRAAx] rationalLE (norm (inst2 P.source l x) (P.width x zero) zero) R := by
  intro P
  ipra_rw [s.source_at Y j a l x] using [subst_norm,subst_rationalLE]
  exact embedded_segment_le inside (transitive (column_cap_at short hj) cap)

#print axioms source_at
#print axioms source_norm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program
