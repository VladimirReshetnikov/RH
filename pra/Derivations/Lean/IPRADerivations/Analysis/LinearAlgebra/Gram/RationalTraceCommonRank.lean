import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceFlagGram
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFieldRowInverse

/-! # Shared rank from a common family at its last occupied block

At least one leading row must be nonzero. The trace comparison
rules out a unilateral zero and field linearity makes the first
row surjective. This gives the initial occurrence used by the
rank calculation. No inverse or norm test on either row is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalBlockTriangular (zeroMat)
open RationalBorderedColumns (minorBlock)
open RationalIntegralPlane
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (basisTraceGram_symmetric)
open RationalTailSystem (occurs solvable_of_field_row)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : TraceProgram n} {z : FrameModel n}
variable {l : TraceLift n} {x : CutData n} {s : FrameInput n}
variable {P A u N f X J i k C D : PTm n}

theorem CellSource.first_of_common (a : p.CellSource Γ l x z s P A u N f X J i)
    (small : Γ ⊢[PRAAx] le x.rank z.blocks)
    (row : Γ ⊢[PRAAx] isBlockAlgMat p.E p.a one k (two*f) C) :
    let h := two*f
    let d := u*h
    let r := z.blocks*h
    let F := inclusions (p.g*h) h r
    (Γ ⊢[PRAAx] flagComparisons X (p.g*h) d z.blocks h) →
    (Γ ⊢[PRAAx] occurs (matMul X F d d (r+h)) F C D d (x.rank*h) h (k*h)) →
    (Γ ⊢[PRAAx] neg (matEq C (zeroMat h (k*h)) h (k*h) ⋏ matEq D (zeroMat h (k*h)) h (k*h))) →
    (Γ ⊢[PRAAx] firstBlock X (p.g*h) d z.blocks x.rank h) := by
  intro h d r F tests pair nz
  have dim : Γ ⊢[PRAAx] u ≐ p.g+one+(z.blocks+z.blocks) := by rw [a.size]; exact .eqRefl _
  have iso := a.iso
  rw [a.metric] at iso
  have st := basisTraceGram_symmetric _ _ _ _ a.field.andE₂.andE₁
  have same := occurrence_zero_iff a.pos a.hn dim st a.field.andE₂.andE₂.andE₂.andE₂
    a.sim.andE₂ a.motion small tests iso pair
  have left : Γ ⊢[PRAAx] neg (matEq C (zeroMat h (k*h)) h (k*h)) :=
    .impI (nz.wk.impE (.andI Prf.hyp0 (same.wk.iffMp Prf.hyp0)))
  exact solvable_of_field_row a.field.andE₁ row left pair

theorem CellSource.rank_of_common (a : p.CellSource Γ l x z s P A u N f X J i)
    (small : Γ ⊢[PRAAx] le x.rank z.blocks)
    (value : Γ ⊢[PRAAx] p.termValue x z u N f X)
    (row : Γ ⊢[PRAAx] isBlockAlgMat p.E p.a one k (two*f) C) :
    let h := two*f
    let d := u*h
    let r := z.blocks*h
    let m := x.rank*h
    let F := inclusions (p.g*h) h r
    let Z := sourceProducts X N p.g z.blocks h d
    let δ := determinant (minorBlock Z m (monus r m) h) m
    (Γ ⊢[PRAAx] flagComparisons X (p.g*h) d z.blocks h) →
    (Γ ⊢[PRAAx] occurs (matMul X F d d (r+h)) F C D d m h (k*h)) →
    (Γ ⊢[PRAAx] neg (matEq C (zeroMat h (k*h)) h (k*h) ⋏ matEq D (zeroMat h (k*h)) h (k*h))) →
    (Γ ⊢[PRAAx] x.minor ≐ pw N h*magnitude δ) →
    (Γ ⊢[PRAAx] nonzero δ) →
    (Γ ⊢[PRAAx] p.rankCell x z u N f X) := by
  intro h d r m F Z δ tests pair nz size det
  exact rank_of_first small value tests (a.first_of_common small row tests pair nz) size det

#print axioms CellSource.first_of_common
#print axioms CellSource.rank_of_common

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
