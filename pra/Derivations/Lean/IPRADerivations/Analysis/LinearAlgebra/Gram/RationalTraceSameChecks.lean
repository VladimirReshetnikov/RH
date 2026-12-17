import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceEntryIndex
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceFrames
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSameEntry

/-! # Diagonal comparisons use the same action for both tests -/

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

structure DiagonalFrames (n : ℕ) extends Frames n where
  dimension : PTm n
  left : EntryIndex n
  right : EntryIndex n

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : TraceProgram n} {r : PairRow n}
variable {z : DiagonalFrames n} {q f : PTm n}

def diagonal (p : TraceProgram n) (r : PairRow n) (z : DiagonalFrames n) (q : PTm n) :=
  let h := two*r.f
  let b := (p.g+one)*h
  let e := two*h
  let H := p.metric r.N h
  let P := p.target r.N h
  let X := p.side p.left p.U r.N h
  let Y := p.side p.right p.U r.N h
  let valid := fun (x : Side n) τ =>
    x.valid P H p.U p.U (p.joint h) z.O b (p.blocks*h) p.width e τ p.clearing r.M r.N r.f
  p.frames r z.toFrames p.U z.dimension ⋏ le one r.x.cut.term ⋏ le one r.y.cut.term ⋏
    valid X z.τ ⋏ valid Y z.σ ⋏
    z.left.check p.left.entries p.left.cut.q r.f q ⋏ z.right.check p.right.entries p.right.cut.q r.f q

theorem same_of_diagonal (pos : Γ ⊢[PRAAx] positive r)
    (cal : Γ ⊢[PRAAx] r.f ≐ f) (data : Γ ⊢[PRAAx] p.diagonal r z q) :
    Γ ⊢[PRAAx] (p.normalized r).sameEntry (pw q f) := by
  dsimp only [diagonal] at data
  ipra_rcases data as ⟨core,hx,hy,left,right,fx,fy⟩
  dsimp only [frames] at core
  ipra_rcases core as ⟨field,pow,first,a,b,hj,ij,ho,sj,pj,forward,back,weight⟩
  have hn := pos.andE₂.andE₂
  have m := metrics hn field
  ipra_rcases m as ⟨sh,ph,sp,pp⟩
  have i := left.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have ht := Common.one_le_mul _ _ i weight
  have cost := priced hn field first a
  have ib := field.andE₂.andE₂.andE₁
  have ic := field.andE₂.andE₂.andE₂.andE₁
  have hb := p.dimension pos.andE₁
  let s := p.moving p.U r.N (two*r.f)
  have cost' := priced hn field first b
  have mx := s.minor_of_index p.left pos.andE₁ cal hx cost sp pp left fx
  have my := s.minor_of_index p.right pos.andE₁ cal hy cost' sp pp right fy
  exact s.same_entry p.left p.right s.Y r.k z.forward z.back
    pos.andE₁ pos.andE₂.andE₁ hn hx hy ht cost cost' ic ib pow hj ij first.andE₁ first.andE₁
    ho hb sp pp sh ph sj pj forward back left right (compatible hn field first first)
    (matEq_refl _ _ _) mx my

#print axioms same_of_diagonal

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
