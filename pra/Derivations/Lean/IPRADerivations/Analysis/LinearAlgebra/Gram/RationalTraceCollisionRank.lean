import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceCommonRank
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalChartField
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFieldPrefixCollision

/-! # Detect a shared trace cell by two rational kernel tests

The source action and the standard columns are field linear. At
a change from independence to dependence, their joint kernel
projection supplies the common family for the trace comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat subst_isBlockAlgMat isBlockAlgMat_matMul)
open RationalBorderedColumns (minorBlock)
open RationalIntegralPlane
open RationalMatrixAlgebra
open RationalMetricGraph.Coordinates (seed_target_field)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalTailSystem (independent field_collision)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : TraceProgram n} {z : FrameModel n}
variable {l : TraceLift n} {x : CutData n} {s : FrameInput n}
variable {P A u N f X J i : PTm n}

theorem CellSource.first_of_collision (a : p.CellSource Γ l x z s P A u N f X J i)
    (small : Γ ⊢[PRAAx] le x.rank z.blocks)
    (lin : Γ ⊢[PRAAx] isBlockAlgMat p.E p.a u u (two*f) X) :
    let h := two*f
    let d := u*h
    let r := z.blocks*h
    let F := inclusions (p.g*h) h r
    let G := matMul X F d d (r+h)
    (Γ ⊢[PRAAx] flagComparisons X (p.g*h) d z.blocks h) →
    (Γ ⊢[PRAAx] independent G F d (x.rank*h)) →
    (Γ ⊢[PRAAx] neg (independent G F d (x.rank*h+h))) →
    (Γ ⊢[PRAAx] firstBlock X (p.g*h) d z.blocks x.rank h) := by
  intro h d r F G tests sep hit
  have dim : Γ ⊢[PRAAx] u ≐ p.g+one+(z.blocks+z.blocks) := by rw [a.size]; exact .eqRefl _
  have comm := a.field.andE₁.andE₁
  have std : Γ ⊢[PRAAx] isBlockAlgMat p.E p.a u (z.blocks+one) h F := seed_target_field dim comm
  have moved := isBlockAlgMat_matMul comm.andE₁ lin std
  have width : Γ ⊢[PRAAx] (z.blocks+one)*h ≐ r+h := by unfold r; ipra_ring
  ipra_rw [width] at moved using [subst_isBlockAlgMat,subst_matMul]
  have bound : Γ ⊢[PRAAx] lt x.rank (z.blocks+one) := by
    have step : Γ ⊢[PRAAx] z.blocks+one ≐ succ z.blocks := by ipra_ring
    ipra_rw [step]
    exact Order.lt_succ_of_le small
  ipra_obtain ⟨row,pair,nz⟩ := field_collision a.field.andE₁ moved std bound sep hit
  exact a.first_of_common small row tests pair nz

theorem CellSource.rank_of_collision (a : p.CellSource Γ l x z s P A u N f X J i)
    (small : Γ ⊢[PRAAx] le x.rank z.blocks)
    (value : Γ ⊢[PRAAx] p.termValue x z u N f X)
    (lin : Γ ⊢[PRAAx] isBlockAlgMat p.E p.a u u (two*f) X) :
    let h := two*f
    let d := u*h
    let r := z.blocks*h
    let m := x.rank*h
    let F := inclusions (p.g*h) h r
    let G := matMul X F d d (r+h)
    let Z := sourceProducts X N p.g z.blocks h d
    let δ := determinant (minorBlock Z m (monus r m) h) m
    (Γ ⊢[PRAAx] flagComparisons X (p.g*h) d z.blocks h) →
    (Γ ⊢[PRAAx] independent G F d m) →
    (Γ ⊢[PRAAx] neg (independent G F d (m+h))) →
    (Γ ⊢[PRAAx] x.minor ≐ pw N h*magnitude δ) →
    (Γ ⊢[PRAAx] nonzero δ) →
    (Γ ⊢[PRAAx] p.rankCell x z u N f X) := by
  intro h d r m F G Z δ tests sep hit size det
  exact rank_of_first small value tests (a.first_of_collision small lin tests sep hit) size det

#print axioms CellSource.first_of_collision
#print axioms CellSource.rank_of_collision

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
