import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceFullCell
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceCellChecks

/-! # Cells with a common tail and a shared final block

The cut rank fixes the leading width. Use all remaining standard
columns in the two shared tails. Only the leading minors enter the
nonvanishing tests. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 27000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram

open_ipra
open RationalBlockMatrices (vcatMat)
open RationalBlockTriangular (zeroMat)
open RationalBorderedColumns (tailBlock minorBlock)
open RationalIntegralPlane
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (basisTraceGram traceForm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

structure SharedColumns (n : ℕ) where
  front : PTm n
  forward : PTm n
  back : PTm n
  reverse : PTm n
  last : PTm n
  first : PTm n
  change : PTm n

def sharedCell (p : TraceProgram n) (x : CutData n) (z : FrameModel n) (b : SharedColumns n)
    (P V u N f : PTm n) :=
  let h := two*f
  let m := x.rank*h
  let k := monus (z.blocks*h) m
  let w := m+k
  let d := u*h
  let j := p.g*h
  let T := basisTraceGram p.E p.C h
  let G := traceForm T (lattice N p.g z.blocks h) u h
  let F := inclusions j h w
  let B := sourceColumns z.motion j h w d
  let c := rows (middleChange P N (monus p.g one*h) h) j h w
  let W := (c.compose z.motion j h d w).products F N h w d
  let Z := c.products B N h w d
  let M := magnitude (determinant (minorBlock Z m k h) m)
  let pad := fun D => vcatMat D (zeroMat h k) w h k
  le x.rank z.blocks ⋏ x.term ≐ zero ⋏ x.minor ≐ pw N h*M ⋏
    V ≐ cellSection G F B b.front b.back d m k ⋏
    matEq (matMul B (pad (tailBlock b.front m k)) d (w+h) k)
      (matMul F (pad b.forward) d (w+h) k) d k ⋏
    matEq (matMul F (pad (tailBlock b.back m k)) d (w+h) k)
      (matMul B (pad b.reverse) d (w+h) k) d k ⋏
    matEq (matMul B (vcatMat b.last (identityMat h) w h h) d (w+h) h)
      (matMul F (vcatMat b.first b.change w h h) d (w+h) h) d h ⋏
    nonzero (determinant (minorBlock W m k h) m) ⋏ nonzero (determinant (minorBlock Z m k h) m)

variable {p : TraceProgram n} {z : FrameModel n} {s : FrameInput n} {l : TraceLift n}
variable {x : CutData n} {P A u N f X J i V : PTm n} {b : SharedColumns n}

theorem CellSource.shared_ready (a : p.CellSource Γ l x z s P A u N f X J i)
    (ok : Γ ⊢[PRAAx] p.sharedCell x z b P V u N f) :
    let h := two*f
    let O := retractPositive P (monus p.g one*h) h
    p.sectionReady Γ l x z V O u N f X (sourceIndex X p.g z.blocks u h) := by
  intro h O
  have dim : Γ ⊢[PRAAx] u ≐ p.g+one+(z.blocks+z.blocks) := by rw [a.size]; exact .eqRefl _
  have width := (eq_add_of_le (mul_le_mul_right h ok.andE₁)).eqSymm
  have image := a.image
  have gens := a.gens
  have iso := a.iso
  rw [a.blocks,a.rowWidth] at image
  rw [a.rowWidth] at gens
  rw [a.metric] at iso
  have facts := ok.andE₂
  have parts := facts.andE₂.andE₂
  have tails := parts.andE₂
  have ends := tails.andE₂.andE₂
  exact cell_checks a.hf a.hn a.field a.top a.nx a.inv a.chart a.motion a.pos dim a.ix a.sim.andE₁
    a.lin a.values a.kept image gens a.blocks a.rowWidth a.form width (.eqRefl _) a.clear facts.andE₁
    a.count parts.andE₁ a.sim.andE₂ iso a.real.andE₁ a.idx facts.andE₂.andE₁ a.scale
    tails.andE₁ tails.andE₂.andE₁ ends.andE₁ ends.andE₂.andE₁ ends.andE₂.andE₂

#print axioms CellSource.shared_ready

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
