import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphColumns
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceWeightedFrame

/-! # Read both projections of a section of a weighted frame -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram

open_ipra
open RationalBlockTriangular (zeroMat)
open RationalMatrixAlgebra
open RationalMetricGraph (section_columns)
open RationalPositiveDefiniteInverse (ratInv)
open RationalStarAlgebraTraceForm (basisTraceGram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : TraceProgram n} {z : FrameModel n}
variable {N u h W m L U : PTm n}

private theorem read_width {X Y Z V b k d w : PTm n}
    (dim : Γ ⊢[PRAAx] b ≐ k) (act : Γ ⊢[PRAAx] U ≐ V)
    (src : Γ ⊢[PRAAx] matEq (matMul X W k d w) Z k w)
    (tgt : Γ ⊢[PRAAx] matEq (matMul Y W k d w) (matMul V Z k k w) k w) :
    Γ ⊢[PRAAx] matEq (matMul X W b d w) Z b w ⋏
      matEq (matMul Y W b d w) (matMul U Z b b w) b w := by
  ipra_rw [dim, act] using [subst_matEq, subst_matMul]
  exact .andI src tgt

theorem read_section (Z w : PTm n)
    (act : Γ ⊢[PRAAx] U ≐ z.traceAction (basisTraceGram p.E p.C h) (p.g*h) h (u*h))
    (graph : Γ ⊢[PRAAx] p.weightedGraph z u N h)
    (vol : Γ ⊢[PRAAx] p.weightedVolume z W u m N h L) :
    let k := p.g*h
    let b := (p.g+one)*h
    let d := u*h
    let r := z.blocks*h
    ∃ B : PTm n, Γ ⊢[PRAAx] matEq (matMul (z.constraints k h d) B (r+r) d w)
      (zeroMat (r+r) w) (r+r) w ⋏ matEq (matMul (z.projected k h d) B b d w) Z b w ⋏
      matEq (matMul (z.reversed k h d) B b d w) (matMul U Z b b w) b w := by
  intro k b d r
  let T := basisTraceGram p.E p.C h
  let X := z.traceHead T k h d
  let F := z.traceImage T k h d
  have dim : Γ ⊢[PRAAx] b ≐ k+h := by unfold b k; ipra_ring
  have rows := section_columns Z w (A := z.projected k h d) (X := X) (matEq_refl F (k+h) (k+h))
    vol.andE₂.andE₁ vol.andE₂.andE₂.andE₁ graph.andE₁.andE₂
  exact ⟨_, .andI rows.andE₁ (read_width dim act rows.andE₂.andE₁ rows.andE₂.andE₂)⟩

#print axioms read_section

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
