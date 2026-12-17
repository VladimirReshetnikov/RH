import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceFullCell
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceCellChecks
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSourceMinor
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSourceFlags
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceFlagLast

/-! # Cells with a common tail and a shared final block

The cut rank fixes the leading width. Use all remaining standard
columns in the two shared tails. Only one leading minor needs to
be nonzero. The inner inverses compute both tails and the
last block from two image tests and the leading minor. Read both
tests on the forward action. The isometry forces the opposite
last coefficient to be invertible. The solved final block makes
the ordinary source term vanish. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 27000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram

open_ipra
open RationalBorderedColumns (minorBlock)
open RationalTailSystem (front prefixRows solve_tail solve_last)
open RationalIntegralBlocks (integer_basis_trace)
open RationalIntegralPlane
open RationalMatrixAlgebra
open RationalMetricPairing (isometry_nonzero)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (basisTraceGram basisTraceGram_symmetric traceForm)
open RationalSymmetricFactorization (symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sharedSection (G F B d m k : PTm n) :=
  let w := m+k
  let A := front B d w
  let C := front F d w
  cellSection G F B (prefixRows A C d m k w) (prefixRows C A d m k w) d m k

def sharedMinor (p : TraceProgram n) (x : CutData n) (z : FrameModel n)
    (u N f X : PTm n) :=
  let h := two*f
  let m := x.rank*h
  let k := monus (z.blocks*h) m
  let d := u*h
  let Z := sourceProducts X N p.g z.blocks h d
  let M := magnitude (determinant (minorBlock Z m k h) m)
  x.minor ≐ pw N h*M ⋏
    flagTests X (p.g*h) d m k h ⋏
    nonzero (determinant (minorBlock Z m k h) m)

def sharedCell (p : TraceProgram n) (x : CutData n) (z : FrameModel n)
    (V u N f X : PTm n) :=
  let h := two*f
  let m := x.rank*h
  let k := monus (z.blocks*h) m
  let T := basisTraceGram p.E p.C h
  let G := traceForm T (lattice N p.g z.blocks h) u h
  let F := inclusions (p.g*h) h (m+k)
  let B := sourceColumns z.motion (p.g*h) h (m+k) (u*h)
  le x.rank z.blocks ⋏ V ≐ sharedSection G F B (u*h) m k ⋏
    p.termValue x z u N f X ⋏ p.sharedMinor x z u N f X

variable {p : TraceProgram n} {z : FrameModel n} {s : FrameInput n} {l : TraceLift n}
variable {x : CutData n} {P A u N f X J i V : PTm n}

private theorem transfer_minor {a b : PTm n} (eq : Γ ⊢[PRAAx] a ≐ b)
    (nz : Γ ⊢[PRAAx] nonzero b)
    (size : Γ ⊢[PRAAx] x.minor ≐ pw N (two*f)*magnitude b) :
    Γ ⊢[PRAAx] nonzero a ⋏ x.minor ≐ pw N (two*f)*magnitude a := by
  ipra_rw [eq] using [subst_nonzero,subst_magnitude]
  exact .andI nz size

theorem CellSource.shared_ready (a : p.CellSource Γ l x z s P A u N f X J i)
    (ok : Γ ⊢[PRAAx] p.sharedCell x z V u N f X) :
    let h := two*f
    let O := retractPositive P (monus p.g one*h) h
    p.sectionReady Γ l x z V O u N f X (sourceIndex X p.g z.blocks u h) ∧
      (Γ ⊢[PRAAx] x.term ≐ zero) := by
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
  have ny := isometry_nonzero (lattice_nonsingular a.metric a.field a.pos dim) a.iso
  have pulled := source_minor P a.pos a.hn dim width a.motion a.nx ny
  have st := basisTraceGram_symmetric _ _ _ _ a.field.andE₂.andE₁
  have nt := symmetric_positive_nonzero _ _ st a.field.andE₂.andE₂.andE₂.andE₂
  have last := solve_last parts.andE₁.andE₂
  have nz := flag_last_nonzero a.pos a.hn dim width st nt a.sim.andE₂ a.motion ny iso last
  have tests := shared_congr pulled.andE₁
    (shared_of_tail (p.g*h) a.nx nz parts.andE₁.andE₁ last)
  have minor := transfer_minor (x := x) pulled.andE₂ parts.andE₂ facts.andE₂.andE₁
  have systems := share_of_inclusions P N _ a.pos dim width minor.andE₁ tests
  have it := integer_basis_trace a.field.andE₂.andE₁ a.field.andE₂.andE₂.andE₂.andE₁
    a.field.andE₂.andE₂.andE₁
  have endCols := solve_last systems.andE₂.andE₂
  have vanish := source_term_zero a.pos a.hn (Common.one_le_mul _ _ Common.one_le_two a.hf)
    dim width st it nt a.sim.andE₂ a.motion a.nx ny iso endCols
  have term : Γ ⊢[PRAAx] x.term ≐ zero := facts.andE₁.eqTrans vanish
  refine ⟨?_,term⟩
  exact cell_checks a.hf a.hn a.field a.top a.nx a.inv a.chart a.motion a.pos dim a.ix a.sim.andE₁
    a.lin a.values a.kept image gens a.blocks a.rowWidth a.form width (.eqRefl _) a.clear term
    a.count ok.andE₂.andE₁ a.sim.andE₂ iso a.real.andE₁ a.idx minor.andE₂ a.scale
    (solve_tail h systems.andE₁) (solve_tail h systems.andE₂.andE₁) endCols
    minor.andE₁

#print axioms CellSource.shared_ready

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
