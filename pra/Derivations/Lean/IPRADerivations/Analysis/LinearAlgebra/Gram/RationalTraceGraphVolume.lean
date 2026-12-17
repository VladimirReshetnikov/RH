import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceGraphMotion

/-! # The graph lift uses the original volume estimate

The enlargement only changes the presentation of the section. The
image, its inverse and the cleared index remain the same. The rank
bound uses the number of generator coordinates alone. -/

set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram

open_ipra
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalMatrixAlgebra
open RationalGramFactors (subst_disc)
open RationalPositiveDefiniteInverse (ratInv subst_ratInv)
open RationalSupMetric (subst_denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p : TraceProgram n} {z : FrameModel n} {s : FrameInput n} {l : TraceLift n}
variable {x : CutData n} {u N f X : PTm n}

private theorem resize_columns {b b' d a Q D L V : PTm n} (e j : PTm n)
    (cols : Γ ⊢[PRAAx] b ≐ b')
    (il : Γ ⊢[PRAAx] integerRect L l.m d)
    (iv : Γ ⊢[PRAAx] integerRect V d b')
    (ker : Γ ⊢[PRAAx] matEq (matMul Q V a d b') (zeroMat a b') a b') :
    Γ ⊢[PRAAx] (l.graph Q D V (matMul D V b' d b') L a b e d j).columns b := by
  ipra_rw [← cols] at iv using [subst_integerRect]
  ipra_rw [← cols] at ker using [subst_matEq,subst_matMul,subst_zeroMat]
  exact TraceLift.graph_columns (l := l) e j il iv ker
    (matEq_of_eq (matMul_congr (.eqRefl D) (.eqRefl V) cols (.eqRefl d) cols))

theorem graph_volume (fit : Γ ⊢[PRAAx] l.fits (u*(two*f)) (two*x.rank*f))
    (vol : Γ ⊢[PRAAx] p.weightedVolume z s.columns u s.width N (two*f) l.scale)
    (il : Γ ⊢[PRAAx] integerRect (generatorMap z X p.g u (two*f) l.m) l.m (u*(two*f))) :
    let h := two*f
    let y := p.graphLift l z X u h
    let b := (p.g+one)*h
    let d := u*h
    (Γ ⊢[PRAAx] x.index ≐ z.clearedIndex s.columns d s.width N h) →
    (Γ ⊢[PRAAx] x.minor ≐ z.fullMinor (p.g*h) h d N) →
    (Γ ⊢[PRAAx] y.columns b ⋏ y.volume x (p.metric N h) b (s.index d) f ⋏ le one x.index) := by
  intro h y b d idx minor
  dsimp only [weightedVolume] at vol
  ipra_rcases vol as ⟨iv,ker,inv,pos,bound⟩
  have cols : Γ ⊢[PRAAx] (p.g+one)*h ≐ p.g*h+h := by ipra_ring
  have split := resize_columns (l := l) (D := z.projected (p.g*h) h d)
    (two*h) (p.g*h) cols il iv ker
  have rk := y.column_bound b fit.andE₂
  refine .andI split (.andI (.andI ?_ (.andI rk ?_)) (le_congr (.eqRefl _) idx.eqSymm pos))
  · change Γ ⊢[PRAAx] matEq (matMul (ratInv y.F b) y.F b b b) (identityMat b) b b
    unfold b
    ipra_rw [cols] using [subst_matEq,subst_matMul,subst_ratInv,subst_identityMat]
    exact inv
  · unfold b
    ipra_rw [idx,minor,cols] using [subst_magnitude,subst_denominatorOf,subst_disc]
    exact bound

#print axioms graph_volume

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
