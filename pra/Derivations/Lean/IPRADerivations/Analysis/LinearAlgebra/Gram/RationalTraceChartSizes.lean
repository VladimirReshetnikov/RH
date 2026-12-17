import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceChartRead
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceFrameVolume

/-! # Use the same isotropic chart for trace sizes and volume -/

set_option autoImplicit false
set_option maxHeartbeats 340000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram

open_ipra

open GaussianRationalSyntheticBounds (natCode)
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalDeterminantOrder (diagLe)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (subst_metricGram)
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (subst_determinant)
open RationalStarAlgebraTraceForm (basisTraceGram blockMetric starAdjoint)
open TracePair (frameTerm)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : TraceProgram n}
variable {B w u N f J i : PTm n} {z : FrameModel n} {l : TraceLift n} {x : CutData n}

/-- The inverse trace bound and real basis are shared by all chart evaluations. -/
def realData (p : TraceProgram n) (N f J i : PTm n) :=
  let h := two*f
  let T := basisTraceGram p.E p.C h
  diagLe (ratInv T h) (identityMat h) h ⋏ (p.moving p.U N h).realColumns h f J i

private theorem real_change (s t : TracePair n) (e : s.E = t.E) (c : s.C = t.C) :
    s.realColumns (two*f) f J i = t.realColumns (two*f) f J i := by
  unfold TracePair.realColumns
  rw [e,c]

private theorem real_for (V : PTm n) (real : Γ ⊢[PRAAx] p.realData N f J i) :
    Γ ⊢[PRAAx] (p.moving V N (two*f)).realColumns (two*f) f J i := by
  rw [real_change (p.moving V N (two*f)) (p.moving p.U N (two*f))
    (Eq.trans (b := p.E) rfl rfl) (Eq.trans (b := p.C) rfl rfl)]
  exact real.andE₂

def chartTerm (p : TraceProgram n) (z : FrameModel n) (w N h : PTm n) :=
  let r := z.blocks*h
  let Y := z.chart.pulled z.motion (p.g*h) h (w*h) r
  let M := z.chart.products Y N h r (w*h)
  let P := starAdjoint (basisTraceGram p.E p.C h) M (z.blocks+one) (z.blocks+one) h
  frameTerm M P N z.blocks h

def chartAction (p : TraceProgram n) (z : FrameModel n) (w h : PTm n) :=
  z.chart.transform z.motion (p.g*h) h (w*h) (z.blocks*h)

def linear (p : TraceProgram n) (z : FrameModel n) (w h : PTm n) :=
  w ≐ p.g+one+(z.blocks+z.blocks) ⋏ z.chart.linear p.E p.a p.g z.blocks w h ⋏
    isBlockAlgMat p.E p.a w w h z.motion

theorem chart_sizes (hf : Γ ⊢[PRAAx] le one f) (hn : Γ ⊢[PRAAx] le one N)
    (field : Γ ⊢[PRAAx] p.fieldData (two*f)) (real : Γ ⊢[PRAAx] p.realData N f J i)
    (lin : Γ ⊢[PRAAx] p.linear z w (two*f)) :
    let h := two*f
    let T := basisTraceGram p.E p.C h
    let U := p.chartAction z w h
    let m := z.minor (p.g*h) h (w*h) N
    (Γ ⊢[PRAAx] z.realizes l x B (blockMetric T p.g h) (scaleMat (natCode N) T h h)
      (p.g*h) ((p.g+one)*h) (w*h) u N f) →
    (Γ ⊢[PRAAx] p.action N h U ⋏ le one m ⋏
      (p.moving U N h).sizes h N (p.chartTerm z w N h) m) := by
  intro h T U m geo
  have ok := geo.andE₁
  dsimp only [FrameModel.checksAt] at ok
  ipra_rcases ok as ⟨_,_,nz,_,iso,chart,_,_,_,prod,top,bot⟩
  unfold fieldData at field
  ipra_rcases field as ⟨alg,star,basis,ic,pos⟩
  have ht : Γ ⊢[PRAAx] le one h := Common.one_le_mul _ _ Common.one_le_two hf
  have cols : Γ ⊢[PRAAx] (z.blocks+one)*h ≐ z.blocks*h+h := by ipra_ring
  have prod' : Γ ⊢[PRAAx] RationalPrimeValuation.nonzero (RationalScalarDeterminantGaussianEmbedding.determinant
      (z.chart.products (z.chart.pulled z.motion (p.g*h) h (w*h) (z.blocks*h)) N h (z.blocks*h) (w*h))
      ((z.blocks+one)*h)) := by
    ipra_rw [cols] using [subst_nonzero,subst_determinant]
    exact prod
  have data := TracePair.order_sizes (N := N) (f := f) (J := J) (i := i)
    (g := p.g) (d := w) (t := z.blocks) (F := z.motion) (G := z.metric) z.chart
    ht hn lin.andE₁ alg star basis ic
    lin.andE₂.andE₁ lin.andE₂.andE₂ nz iso chart pos real.andE₁ (real_for U real) top bot prod'
  ipra_rcases data as ⟨rep,block,_,_,minor,sizes⟩
  refine .andI (.andI block ?_) (.andI minor sizes)
  have size : Γ ⊢[PRAAx] (p.g+one)*h ≐ p.g*h+h := by ipra_ring
  ipra_rw [size] using [subst_matEq,subst_metricGram]
  exact rep.andE₁

#print axioms chart_sizes

def selectedChart (p : TraceProgram n) (z : FrameModel n) (x : CutData n) (U w N f : PTm n) :=
  let h := two*f
  p.linear z w h ⋏ U ≐ p.chartAction z w h ⋏ x.term ≐ p.chartTerm z w N h

theorem chart_norm {U : PTm n} (hf : Γ ⊢[PRAAx] le one f) (hn : Γ ⊢[PRAAx] le one N)
    (field : Γ ⊢[PRAAx] p.fieldData (two*f)) (real : Γ ⊢[PRAAx] p.realData N f J i)
    (sel : Γ ⊢[PRAAx] p.selectedChart z x U w N f) :
    let h := two*f
    let T := basisTraceGram p.E p.C h
    let y := p.moving U N h
    (Γ ⊢[PRAAx] z.realizes l x B (blockMetric T p.g h) (scaleMat (natCode N) T h h)
      (p.g*h) ((p.g+one)*h) (w*h) u N f) →
    (Γ ⊢[PRAAx] le one l.scale ⋏ le (pw l.scale two) (pw (y.discriminant h) y.v)) →
    (Γ ⊢[PRAAx] p.action N h U ⋏ l.norm x y N f) := by
  intro h T y geo scale
  have calcData := chart_sizes hf hn field real sel.andE₁ geo
  have minor := geo.andE₂.andE₂.andE₂.andE₂.andE₁
  have act := sel.andE₂.andE₁
  exact .andI (read_action act calcData.andE₁)
    (.andI (read_sizes p act sel.andE₂.andE₂ minor calcData.andE₂.andE₂)
      (.andI (le_congr (.eqRefl _) minor.eqSymm calcData.andE₂.andE₁) scale))

#print axioms chart_norm

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
