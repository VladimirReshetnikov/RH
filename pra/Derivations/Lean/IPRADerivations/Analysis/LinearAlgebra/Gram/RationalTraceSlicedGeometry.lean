import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceChartColumns
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceWidth

/-! # Frame geometry with the integral lift and its inverse computed from the chart -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockTriangular (matAdd)
open RationalIntegralBlocks (integerRect)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra (matEq matMul)
open RationalPrimeValuation (subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (subst_determinant)
open RationalSelectedTests (forms)
open RationalStarAlgebraTraceForm (basisTraceGram blockMetric)
open RationalSymmetricFactorization (symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def TraceLift.testEquation (l : TraceLift n) (s : TracePair n) (H f K : PTm n) :=
  let h := two*f
  let b := s.v*h
  let e := two*h
  let d := l.m+l.k
  integerRect l.R e d ⋏
    matEq (matMul (forms H (s.tests h) b e) (l.image b) e b d)
      (matAdd l.R (matMul K l.kernel e l.a d) e d) e d

namespace TraceProgram

def sliced (p : TraceProgram n) (l : TraceLift n) (x : CutData n) (c : TraceLift.Corrections n)
    (z : FrameModel n) (s : FrameInput n) (U O u N f : PTm n) :=
  let h := two*f
  let d := u*h
  let H := p.metric N h
  let R := basisTraceGram p.E p.C h
  let y := p.moving U N h
  let t := l.fromChart z p.g u h
  p.selectedChart z x U u N f ⋏ t.testEquation y H f c.test ⋏
    t.projection y c H (p.joint h) O (p.blocks*h) p.width f ⋏
    z.checksAt s.columns (blockMetric R p.g h) (scaleMat (natCode N) R h h)
      (p.g*h) h d s.width N (pw (y.discriminant h) y.v) ⋏
    x.index ≐ z.index s.columns d s.width h ⋏ x.minor ≐ z.minor (p.g*h) h d N

theorem geometric_of_sliced {p : TraceProgram n} {z : FrameModel n} {s : FrameInput n}
    {l : TraceLift n} {x : CutData n} {c : TraceLift.Corrections n} {U O u N f : PTm n}
    (hn : Γ ⊢[PRAAx] le one N) (field : Γ ⊢[PRAAx] p.fieldData (two*f))
    (fit : Γ ⊢[PRAAx] l.fits (u*(two*f)) (two*x.rank*f))
    (ok : Γ ⊢[PRAAx] p.sliced l x c z s U O u N f) :
    Γ ⊢[PRAAx] p.geometric (l.fromChart z p.g u (two*f)) x c z s U O u N f := by
  dsimp only [sliced] at ok
  ipra_rcases ok as ⟨sel,eq,proj,model,idx,minor⟩
  have good := metrics hn field
  have nz := symmetric_positive_nonzero _ _ good.andE₁ good.andE₂.andE₁
  have dim : Γ ⊢[PRAAx] (p.g+one)*(two*f) ≐ p.g*(two*f)+two*f := by ipra_ring
  ipra_rw [dim] at nz using [subst_nonzero,subst_determinant]
  have cols := TraceLift.chart_columns (z := z) (l := l) hn fit.andE₁ nz model
  unfold TraceLift.columns at cols
  ipra_rcases cols as ⟨ix,iz,src⟩
  have bound := (l.fromChart z p.g u (two*f)).column_bound ((p.g+one)*(two*f)) fit.andE₂
  exact .andI sel (.andI (.andI ix (.andI iz (.andI src eq))) (.andI proj
    (.andI model (.andI (.eqRefl _) (.andI (.eqRefl _) (.andI idx (.andI minor bound)))))))

#print axioms geometric_of_sliced

end TraceProgram

end LeanProofs.IPRA.Analysis.PairedDiscriminants
