import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFieldFlagComparisons
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceCollisionRank

/-! # Adjacent characters on the original trace action

Use the standard frame and its direct image before the positive
transport. The same field data used at the cut suffice to pass
from scalar tests to all comparisons in the shared case. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat subst_isBlockAlgMat isBlockAlgMat_matMul)
open RationalIntegralPlane
open RationalMatrixAlgebra
open RationalMetricGraph.Coordinates (seed_target_field)
open RationalTailSystem (fieldProbes comparisons_of_probes)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def RationalIntegralPlane.flagCharacters (X g u s h : PTm n) :=
  let F := inclusions (g*h) h (s*h)
  fieldProbes (matMul X F (u*h) (u*h) (s*h+h)) F u s h

namespace PairedDiscriminants.TraceProgram

variable {p : TraceProgram n} {z : FrameModel n} {l : TraceLift n} {x : CutData n} {s : FrameInput n}
variable {P A u N f X J i : PTm n}

theorem CellSource.comparisons_of_characters (a : p.CellSource Γ l x z s P A u N f X J i)
    (lin : Γ ⊢[PRAAx] isBlockAlgMat p.E p.a u u (two*f) X)
    (tests : Γ ⊢[PRAAx] flagCharacters X p.g u z.blocks (two*f)) :
    let h := two*f
    Γ ⊢[PRAAx] flagComparisons X (p.g*h) (u*h) z.blocks h := by
  intro h
  have dim : Γ ⊢[PRAAx] u ≐ p.g+one+(z.blocks+z.blocks) := by rw [a.size]; exact .eqRefl _
  have comm := a.field.andE₁.andE₁
  have std := seed_target_field dim comm
  have moved := isBlockAlgMat_matMul comm.andE₁ lin std
  have width : Γ ⊢[PRAAx] (z.blocks+one)*h ≐ z.blocks*h+h := by ipra_ring
  ipra_rw [width] at moved using [subst_isBlockAlgMat,subst_matMul]
  exact comparisons_of_probes a.field.andE₁ moved std tests

#print axioms CellSource.comparisons_of_characters

end PairedDiscriminants.TraceProgram
end LeanProofs.IPRA.Analysis
