import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceDiagramLifts
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSameChecks
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceLiftIndex

/-! # Verify the diagonal comparison on the original lattice presentations -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalMatrixAlgebra (matEq)
open RationalStarAlgebraTraceForm (traceForm basisTraceGram)
open RationalSymmetricFactorization (symmetric positivePivots)
open TraceProgram (positive)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d : TraceDiagram n} {r : PairRow n}

structure Diagonal (n : ℕ) extends Witness n where
  first : EntryIndex n
  second : EntryIndex n

def indices (d : TraceDiagram n) (r : PairRow n) (z : Diagonal n) (q : PTm n) :
    TraceProgram.DiagonalFrames n :=
  let h := two*r.f
  let p := d.atRow false r
  let H := p.metric r.N h
  let s := p.moving d.U r.N h
  let j := d.blocks*h
  ⟨d.frames false r z.toWitness, z.u*h,
    d.left.carry (keys r).left s H d.U d.U r.M r.f j q z.first,
    d.right.carry (keys r).right s H d.U d.U r.M r.f j q z.second⟩

def diagonalComparison (d : TraceDiagram n) (r : PairRow n) (z : Diagonal n) (q : PTm n) :=
  le one r.x.cut.term ⋏ le one r.y.cut.term ⋏
    z.first.check d.left.R (d.left.m+d.left.k) r.f q ⋏
    z.second.check d.right.R (d.right.m+d.right.k) r.f q

def diagonal (d : TraceDiagram n) (r : PairRow n) (z : Diagonal n) (q : PTm n) :=
  d.geometry false r z.toWitness ⋏ d.diagonalComparison r z q

theorem diagonal_of_lifts {z : Diagonal n} {q : PTm n}
    (pos : Γ ⊢[PRAAx] positive r) (lifts : Γ ⊢[PRAAx] d.bothLifted false r z.toWitness)
    (ok : Γ ⊢[PRAAx] d.diagonalComparison r z q) :
    let p := d.atRow false r
    let H := p.metric r.N (two*r.f)
    let s := p.moving d.U r.N (two*r.f)
    (Γ ⊢[PRAAx] d.left.testRows s H r.f z.left.test) →
    (Γ ⊢[PRAAx] d.right.testRows s H r.f z.right.test) →
    (Γ ⊢[PRAAx] p.diagonal r (d.indices r z q) q) := by
  intro p H s left right
  unfold diagonalComparison at ok
  ipra_rcases ok as ⟨hx,hy,ix,iy⟩
  have both := lifts.andE₂
  let j := d.blocks*(two*r.f)
  have x := d.left.index (keys r).left s d.U d.U j pos.andE₂.andE₁ left ix
  have y := d.right.index (keys r).right s d.U d.U j pos.andE₂.andE₁ right iy
  exact .andI both.andE₁ (.andI hx (.andI hy (.andI both.andE₂.andE₁.andE₁
    (.andI both.andE₂.andE₂.andE₁ (.andI x y)))))

theorem diagonal_checks {z : Diagonal n} {q : PTm n}
    (pos : Γ ⊢[PRAAx] positive r) (ok : Γ ⊢[PRAAx] d.diagonal r z q) :
    Γ ⊢[PRAAx] (d.atRow false r).diagonal r (d.indices r z q) q := by
  have geo := ok.andE₁
  refine diagonal_of_lifts pos (lifts pos geo) ok.andE₂ ?_ ?_
  · exact geo.andE₂.andE₂.andE₂.andE₁.andE₂.andE₁
  · exact geo.andE₂.andE₂.andE₂.andE₂.andE₁.andE₂.andE₁

#print axioms diagonal_of_lifts
#print axioms diagonal_checks

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram
