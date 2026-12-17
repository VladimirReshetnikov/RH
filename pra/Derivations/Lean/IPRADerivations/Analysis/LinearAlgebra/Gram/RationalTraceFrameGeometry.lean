import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceChartSizes
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceFramePair

/-! # Use the bordered trace metric in both geometric volume estimates -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram

open_ipra

open GaussianRationalSyntheticBounds (natCode)
open RationalIntegralBlocks (integerRect)
open RationalLocalInversion (scaleMat)
open RationalPrimeValuation (subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (subst_determinant)
open RationalStarAlgebraTraceForm (basisTraceGram blockMetric)
open RationalSymmetricFactorization (symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : TraceProgram n}
variable {N f U O d : PTm n}

def geometric (p : TraceProgram n) (l : TraceLift n) (x : CutData n) (c : TraceLift.Corrections n)
    (z : FrameModel n) (s : FrameInput n) (U O w N f : PTm n) :=
  let h := two*f
  let j := p.blocks*h
  let H := p.metric N h
  let R := basisTraceGram p.E p.C h
  let y := p.moving U N h
  p.selectedChart z x U w N f ⋏ l.testRows y H f c.test ⋏ l.projection y c H (p.joint h) O j p.width f ⋏
    z.realizesAt l x s.columns (blockMetric R p.g h) (scaleMat (natCode N) R h h)
      (p.g*h) ((p.g+one)*h) (w*h) s.width N f (pw (y.discriminant h) y.v)

theorem lift_checks {l : TraceLift n} {x : CutData n} {c : TraceLift.Corrections n}
    {z : FrameModel n} {s : FrameInput n}
    {w R i : PTm n} (hf : Γ ⊢[PRAAx] le one f)
    (hn : Γ ⊢[PRAAx] le one N) (field : Γ ⊢[PRAAx] p.fieldData (two*f))
    (real : Γ ⊢[PRAAx] p.realData N f R i)
    (ib : Γ ⊢[PRAAx] integerRect s.columns (w*(two*f)) s.width)
    (scale : Γ ⊢[PRAAx] le one l.scale ⋏
      pw l.scale two ≐ pw ((p.moving U N (two*f)).discriminant (two*f)) (p.g+one))
    (clear : Γ ⊢[PRAAx] p.clearing ≐ x.index*l.weight)
    (h : Γ ⊢[PRAAx] p.geometric l x c z s U O w N f) :
    let k := two*f
    Γ ⊢[PRAAx] p.action N k U ⋏ l.checks x (p.moving U N k) c (p.metric N k) (p.joint k)
      O (p.blocks*k) p.width (s.index (w*k)) p.clearing N f := by
  dsimp only [geometric] at h
  ipra_rcases h as ⟨sel,rows,proj,model⟩
  have geo := FrameModel.realizes_of_cap scale.andE₂ model
  have norm := chart_norm hf hn field real sel geo
    (.andI scale.andE₁ (le_congr (.eqRefl _) scale.andE₂ (le_refl _)))
  have good := metrics hn field
  have nz := symmetric_positive_nonzero _ _ good.andE₁ good.andE₂.andE₁
  have dim : Γ ⊢[PRAAx] (p.g+one)*(two*f) ≐ p.g*(two*f)+two*f := by ipra_ring
  ipra_rw [dim] at nz using [subst_nonzero,subst_determinant]
  have vol := FrameModel.volume hn ib dim nz geo
  refine .andI norm.andE₁ ?_
  exact .andI norm.andE₂ (.andI rows (.andI proj (.andI vol.andE₁ (.andI vol.andE₂ clear))))

theorem frame_columns {x y : Side n} {a : FramePair n} {H V b j t e M : PTm n}
    (ok : Γ ⊢[PRAAx] a.checks x y H U V b j t e d M) :
    Γ ⊢[PRAAx] integerRect a.back.columns d a.back.width ⋏
      integerRect a.forward.columns d a.forward.width := by
  dsimp only [FramePair.checks,FramePair.equations] at ok
  ipra_rcases ok as ⟨_,_,_,_,fw,bk⟩
  exact .andI bk.andE₂.andE₂.andE₁ fw.andE₂.andE₂.andE₁

#print axioms frame_columns
#print axioms lift_checks

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
