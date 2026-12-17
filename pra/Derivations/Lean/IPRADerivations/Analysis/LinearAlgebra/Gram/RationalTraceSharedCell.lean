import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceFullCell
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceCellChecks
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSharedTails

/-! # Cells with a common tail and a shared final block

The cut rank fixes the leading width. Use all remaining standard
columns in the two shared tails. Only the leading minors enter the
nonvanishing tests. The inner inverses compute both tails and the
last block from two image tests and the leading minor. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 27000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram

open_ipra
open RationalBorderedColumns (minorBlock)
open RationalTailSystem (front prefixRows solve_tail solve_last)
open RationalIntegralPlane
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (basisTraceGram traceForm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sharedSection (G F B d m k : PTm n) :=
  let w := m+k
  let A := front B d w
  let C := front F d w
  cellSection G F B (prefixRows A C d m k w) (prefixRows C A d m k w) d m k

def sharedProducts (p : TraceProgram n) (x : CutData n) (z : FrameModel n)
    (P u N f : PTm n) :=
  let h := two*f
  let m := x.rank*h
  let k := monus (z.blocks*h) m
  let w := m+k
  let d := u*h
  let j := p.g*h
  let F := inclusions j h w
  let B := sourceColumns z.motion j h w d
  let c := rows (middleChange P N (monus p.g one*h) h) j h w
  let W := (c.compose z.motion j h d w).products F N h w d
  let Z := c.products B N h w d
  let M := magnitude (determinant (minorBlock Z m k h) m)
  x.term ≐ zero ⋏ x.minor ≐ pw N h*M ⋏
    sharedTests B F d m k h ⋏
    nonzero (determinant (minorBlock W m k h) m) ⋏ nonzero (determinant (minorBlock Z m k h) m)

def sharedCell (p : TraceProgram n) (x : CutData n) (z : FrameModel n)
    (P V u N f : PTm n) :=
  let h := two*f
  let m := x.rank*h
  let k := monus (z.blocks*h) m
  let T := basisTraceGram p.E p.C h
  let G := traceForm T (lattice N p.g z.blocks h) u h
  let F := inclusions (p.g*h) h (m+k)
  let B := sourceColumns z.motion (p.g*h) h (m+k) (u*h)
  le x.rank z.blocks ⋏ V ≐ sharedSection G F B (u*h) m k ⋏ p.sharedProducts x z P u N f

variable {p : TraceProgram n} {z : FrameModel n} {s : FrameInput n} {l : TraceLift n}
variable {x : CutData n} {P A u N f X J i V : PTm n}

theorem CellSource.shared_ready (a : p.CellSource Γ l x z s P A u N f X J i)
    (ok : Γ ⊢[PRAAx] p.sharedCell x z P V u N f) :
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
  have facts := ok.andE₂.andE₂
  have parts := facts.andE₂.andE₂
  have ends := parts.andE₂
  have systems := share_of_inclusions P N _ a.pos dim width ends.andE₂ parts.andE₁
  exact cell_checks a.hf a.hn a.field a.top a.nx a.inv a.chart a.motion a.pos dim a.ix a.sim.andE₁
    a.lin a.values a.kept image gens a.blocks a.rowWidth a.form width (.eqRefl _) a.clear facts.andE₁
    a.count ok.andE₂.andE₁ a.sim.andE₂ iso a.real.andE₁ a.idx facts.andE₂.andE₁ a.scale
    (solve_tail h systems.andE₁) (solve_tail h systems.andE₂.andE₁) (solve_last systems.andE₂.andE₂)
    ends.andE₁ ends.andE₂

#print axioms CellSource.shared_ready

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
