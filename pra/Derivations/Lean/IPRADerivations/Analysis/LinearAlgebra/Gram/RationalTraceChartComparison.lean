import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceFrameComparison
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceFrameGeometry

/-! # The mixed comparison from the images and kernels of two frame charts -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalMatrixAlgebra
open RationalMetricGraph (trace_border)
open RationalPrimeValuation (subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (subst_determinant)
open RationalSymmetricFactorization (symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p : TraceProgram n} {N f U V u K F coords W O : PTm n}
variable {l l' : TraceLift n} {x x' : CutData n} {c c' : TraceLift.Corrections n}
variable {s s' : FrameInput n} {z : FrameModel n}

def chartMaps (z : FrameModel n) (g u h P R : PTm n) :=
  matEq (z.projected (g*h) h (u*h)) P ((g+one)*h) (u*h) ⋏
    matEq (z.constraints (g*h) h (u*h)) R ((z.blocks+z.blocks)*h) (u*h)

theorem chart_comparison (hn : Γ ⊢[PRAAx] le one N)
    (field : Γ ⊢[PRAAx] p.fieldData (two*f))
    (left : Γ ⊢[PRAAx] p.geometric l x c z s U O u N f)
    (right : Γ ⊢[PRAAx] p.geometric l' x' c' (z.changeMotion F coords) s' V O u N f) :
    let h := two*f
    let b := (p.g+one)*h
    let d := u*h
    let r := z.blocks+z.blocks
    let t := z.changeMotion F coords
    let H := p.metric N h
    (Γ ⊢[PRAAx] matEq (matMul z.motion K d d d) F d d) →
    (Γ ⊢[PRAAx] matEq z.metric W d d) →
    (Γ ⊢[PRAAx] chartMaps z p.g u h (l.image b) l.kernel) →
    (Γ ⊢[PRAAx] chartMaps t p.g u h (l'.image b) l'.kernel) →
    (Γ ⊢[PRAAx] isBlockAlgMat p.E p.a (p.g+one) u h (l'.image b) ⋏
      isBlockAlgMat p.E p.a u u h K ⋏ isBlockAlgMat p.E p.a r u h l'.kernel ⋏
      differenceIdentity (p.target N h) H U V (l.image b) (l'.image b) W K l.kernel l'.kernel
        (z.firstCorrection t H (p.g*h) h d) (z.secondCorrection t H (p.g*h) h d) d b (r*h) (r*h)) := by
  intro h b d r t H step gram a a'
  have met := metrics hn field
  have nz := symmetric_positive_nonzero _ _ met.andE₁ met.andE₂.andE₁
  have cols : Γ ⊢[PRAAx] (p.g+one)*(two*f) ≐ p.g*(two*f)+two*f := by ipra_ring
  have rows : Γ ⊢[PRAAx] (z.blocks+z.blocks)*h ≐ z.blocks*h+z.blocks*h := by ipra_ring
  ipra_rw [cols] at nz using [subst_nonzero,subst_determinant]
  dsimp only [geometric] at left right
  ipra_rcases left as ⟨sel,_,_,geo⟩
  ipra_rcases right as ⟨sel',_,_,geo'⟩
  have lin := sel.andE₁
  have blocks := FrameModel.graph_blocks (z := z) field.andE₂.andE₁.andE₁ lin.andE₂.andE₁
    lin.andE₂.andE₂ sel'.andE₁.andE₂.andE₂ geo.andE₁ step a'.andE₁ a'.andE₂
  refine .andI blocks.andE₁ (.andI blocks.andE₂.andE₁ (.andI blocks.andE₂.andE₂ ?_))
  exact FrameModel.comparison (z := z) nz geo.andE₁ geo'.andE₁ step cols rows
    (trace_border _ _ _ _) sel.andE₂.andE₁ sel'.andE₂.andE₁ gram a.andE₁ a'.andE₁ a.andE₂ a'.andE₂

#print axioms chart_comparison

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
