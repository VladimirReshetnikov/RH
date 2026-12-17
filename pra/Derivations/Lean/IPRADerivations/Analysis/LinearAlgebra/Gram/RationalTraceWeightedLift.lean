import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceWeightedSection
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSlicedGeometry

/-! # Split the weighted section and the original constraints at the same cut -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open RationalGramFactors (subst_disc)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv subst_ratInv)
open RationalStarAlgebraTraceForm (basisTraceGram)
open RationalSupMetric (subst_denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace TraceLift

def fromWeighted (l : TraceLift n) (z : FrameModel n) (T g u h : PTm n) :=
  let d := u*h
  let k := g*h
  l.slice (z.constraints k h d) (z.projected k h d) (z.traceHead T k h d) (z.traceImage T k h d)
    ((z.blocks+z.blocks)*h) ((g+one)*h)

theorem weighted_maps (l : TraceLift n) (z : FrameModel n) (T g u h : PTm n)
    (width : Γ ⊢[PRAAx] l.m+l.k ≐ u*h) :
    let y := l.fromWeighted z T g u h
    Γ ⊢[PRAAx] TraceProgram.chartMaps z g u h (y.image ((g+one)*h)) y.kernel :=
  .andI (recover _ _ width) (recover _ _ width)

end TraceLift

namespace TraceProgram

variable {p : TraceProgram n} {z : FrameModel n} {s : FrameInput n} {l : TraceLift n}
variable {x : CutData n} {u N f : PTm n}

theorem weighted_lift (fit : Γ ⊢[PRAAx] l.fits (u*(two*f)) (two*x.rank*f))
    (vol : Γ ⊢[PRAAx] p.weightedVolume z s.columns u s.width N (two*f) l.scale) :
    let h := two*f
    let T := basisTraceGram p.E p.C h
    let y := l.fromWeighted z T p.g u h
    let b := (p.g+one)*h
    let d := u*h
    (Γ ⊢[PRAAx] x.index ≐ z.clearedIndex s.columns d s.width N h) →
    (Γ ⊢[PRAAx] x.minor ≐ z.fullMinor (p.g*h) h d N) →
    (Γ ⊢[PRAAx] y.columns b ⋏ y.volume x (p.metric N h) b (s.index d) f ⋏ le one x.index) := by
  intro h T y b d idx minor
  dsimp only [weightedVolume] at vol
  ipra_rcases vol as ⟨iv,ker,inv,pos,bound⟩
  have rows : Γ ⊢[PRAAx] (z.blocks+z.blocks)*h ≐ z.blocks*h+z.blocks*h := by ipra_ring
  have cols : Γ ⊢[PRAAx] (p.g+one)*h ≐ p.g*h+h := by ipra_ring
  have split := TraceLift.slice_columns (l := l) (P := z.projected (p.g*h) h d)
    fit.andE₁ rows cols iv ker
  have rk := y.column_bound b fit.andE₂
  refine .andI split (.andI (.andI ?_ (.andI rk ?_)) (le_congr (.eqRefl _) idx.eqSymm pos))
  · change Γ ⊢[PRAAx] matEq (matMul (ratInv y.F b) y.F b b b) (identityMat b) b b
    unfold b
    ipra_rw [cols] using [subst_matEq,subst_matMul,subst_ratInv,subst_identityMat]
    exact inv
  · unfold b
    ipra_rw [idx,minor,cols] using [subst_magnitude,subst_denominatorOf,subst_disc]
    exact bound

#print axioms weighted_lift

end TraceProgram

end LeanProofs.IPRA.Analysis.PairedDiscriminants
