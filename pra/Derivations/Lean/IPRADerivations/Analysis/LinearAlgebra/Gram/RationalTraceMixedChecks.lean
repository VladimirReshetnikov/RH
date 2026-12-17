import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceFrames

/-! # Recover a ranked mixed entry from the two integral lifts -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalMatrixAlgebra (matEq matEq_refl)
open RationalMetricGraph (powerBasis)
open RationalStarAlgebraTraceForm (traceForm)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalStarAlgebraTraceForm (basisTraceGram)

structure Lifts (n : ℕ) extends Frames n where
  V : PTm n
  u : PTm n
  g : PTm n
  r : PTm n
  G : PTm n
  A : PTm n
  B : PTm n
  R : PTm n
  S : PTm n
  L : PTm n
  W : PTm n

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : TraceProgram n} {r : PairRow n} {z : Lifts n}

def mixed (p : TraceProgram n) (r : PairRow n) (z : Lifts n) :=
  let h := two*r.f
  let v := p.g+one
  let b := v*h
  let a := z.u*h
  let H := p.metric r.N h
  let P := p.target r.N h
  let G := traceForm (basisTraceGram p.E p.C h) z.G z.u h
  let X := p.side p.left p.U r.N h
  let Y := p.side p.right z.V r.N h
  let lift := fun (x : Side n) τ =>
    x.lifted P H p.U z.V (p.joint h) z.O b (p.blocks*h) p.width (two*h)
      τ p.clearing r.M r.N r.f
  p.frames r z.toFrames z.V a ⋏ p.action r.N h z.V ⋏
    isBlockAlgMat p.E p.a z.u z.u h z.G ⋏ integerMatrix z.G a ⋏
    isBlockAlgMat p.E p.a v z.u h z.B ⋏ isBlockAlgMat p.E p.a z.u z.u h z.back.move ⋏
    isBlockAlgMat p.E p.a z.g z.u h z.S ⋏
    lift X z.τ z.R z.A z.r a ⋏ lift Y z.σ z.S z.B (z.g*h) a ⋏
    differenceIdentity P H p.U z.V z.A z.B G z.back.move z.R z.S z.L z.W a b z.r (z.g*h) ⋏
    (matEq p.U z.V b b ⟶ (p.left.cut.term ≐ zero ⋎ p.right.cut.term ≐ zero))

theorem ranked_of_mixed (pos : Γ ⊢[PRAAx] positive r)
    (data : Γ ⊢[PRAAx] p.mixed r z) :
    Γ ⊢[PRAAx] (p.normalized r).rankedEntry := by
  dsimp only [mixed] at data
  ipra_rcases data as ⟨core,second,hg,ig,hB,hw,hs,left,right,link,off⟩
  dsimp only [frames] at core
  ipra_rcases core as ⟨field,pow,first,a,b,hj,ij,ho,sj,pj,forward,back,weight⟩
  have hn := pos.andE₂.andE₂
  have m := metrics hn field
  ipra_rcases m as ⟨sh,ph,sp,pp⟩
  have i := left.andE₁.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have ht := Common.one_le_mul _ _ i weight
  have cost := priced hn field first a
  have ib := field.andE₂.andE₂.andE₁
  have ic := field.andE₂.andE₂.andE₂.andE₁
  have hb := p.dimension pos.andE₁
  let s := p.moving p.U r.N (two*r.f)
  let t := p.moving z.V r.N (two*r.f)
  have cost' := priced hn field second b
  have hp := cost.andE₁.andE₂.andE₂.andE₂.andE₂.andE₁
  have iso := (of_action hn field first).andE₂.andE₂
  have iso' := (of_action hn field second).andE₂.andE₂
  exact s.mixed_entry p.left p.right t.Y r.k z.forward z.back
    pos.andE₁ pos.andE₂.andE₁ hn ht cost cost' ic ib pow hj ij first.andE₁ second.andE₁ ho
    hp hg ig hB hw hs hb sp pp sh ph sj pj forward back iso iso' left right
    (compatible hn field first second) link off

#print axioms ranked_of_mixed

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
