import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphColumns
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceActionSection

/-! # Read both projections of a section of a frame -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram

open_ipra
open RationalBlockTriangular (zeroMat)
open RationalMatrixAlgebra
open RationalMetricGraph (section_columns)
open RationalPositiveDefiniteInverse (ratInv)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : TraceProgram n} {z : FrameModel n}
variable {u h W U : PTm n}

private theorem read_width {X Y Z b k d w : PTm n}
    (dim : Γ ⊢[PRAAx] b ≐ k)
    (src : Γ ⊢[PRAAx] matEq (matMul X W k d w) Z k w)
    (tgt : Γ ⊢[PRAAx] matEq (matMul Y W k d w) (matMul U Z k k w) k w) :
    Γ ⊢[PRAAx] matEq (matMul X W b d w) Z b w ⋏
      matEq (matMul Y W b d w) (matMul U Z b b w) b w := by
  ipra_rw [dim] using [subst_matEq, subst_matMul]
  exact .andI src tgt

theorem read_section (Z w : PTm n)
    (sec : z.hasSection Γ U p.g u h) :
    let k := p.g*h
    let b := (p.g+one)*h
    let d := u*h
    let r := z.blocks*h
    ∃ B : PTm n, Γ ⊢[PRAAx] matEq (matMul (z.constraints k h d) B (r+r) d w)
      (zeroMat (r+r) w) (r+r) w ⋏ matEq (matMul (z.projected k h d) B b d w) Z b w ⋏
      matEq (matMul (z.reversed k h d) B b d w) (matMul U Z b b w) b w := by
  intro k b d r
  obtain ⟨K, X, data⟩ := sec
  let F := matMul (z.projected k h d) X (k+h) d (k+h)
  have dim : Γ ⊢[PRAAx] b ≐ k+h := by unfold b k; ipra_ring
  have rows := section_columns Z w (A := z.projected k h d) (X := X) (matEq_refl F (k+h) (k+h))
    data.andE₂.andE₁ data.andE₂.andE₂ data.andE₁
  exact ⟨_, .andI rows.andE₁ (read_width dim rows.andE₂.andE₁ rows.andE₂.andE₂)⟩

#print axioms read_section

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
