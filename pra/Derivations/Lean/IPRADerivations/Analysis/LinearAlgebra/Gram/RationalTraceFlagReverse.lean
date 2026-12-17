import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceCutSearch
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIsometricTransport

/-! # Reverse every flag step before testing the leading minor

After solving once with the identity on the moving side, the trace
comparison makes the other leading coefficient an isometry. Its
inverse works at every later position, since the climb preserves
both coefficients. This gives the reverse equations independently
of the determinant of the leading minor. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.Analysis

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalLiftChainExchange (metricGram_id_basis)
open RationalMatrixAlgebra
open RationalMetricGraph (scale_symmetric scale_positive)
open RationalMetricPairing (isometry_nonzero)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalStarAlgebraTraceForm (basisTraceGram_symmetric)
open RationalSymmetricFactorization (symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace RationalTailSystem

theorem reverse_steps {A B C D d j h t : PTm n}
    (tests : Γ ⊢[PRAAx] comparisons A B d j h t)
    (start : Γ ⊢[PRAAx] occurs A B C D d j h h)
    (nz : Γ ⊢[PRAAx] nonzero (determinant D h)) :
    Γ ⊢[PRAAx] steps B A d j h (succ t) := by
  unfold steps
  ipra_enter [hi] with [tests,start,nz] using
    [subst_solvable,subst_occurs,subst_comparisons,subst_nonzero,subst_determinant]
  have pair := climb tests start (Order.le_of_lt_succ hi)
  exact of_basis (matEq_symm (occurrence_columns pair)) nz

#print axioms reverse_steps

end RationalTailSystem

namespace PairedDiscriminants.TraceProgram

open RationalIntegralPlane
open RationalTailSystem (steps solve_last occurs_of_columns comparisons_from reverse_steps)

variable {p : TraceProgram n} {z : FrameModel n} {l : TraceLift n} {x : CutData n} {s : FrameInput n}
variable {P A u N f X J i : PTm n}

theorem CellSource.reverse_of_first (a : p.CellSource Γ l x z s P A u N f X J i)
    (small : Γ ⊢[PRAAx] le x.rank z.blocks) :
    let h := two*f
    let d := u*h
    let r := z.blocks*h
    let F := inclusions (p.g*h) h r
    let G := matMul X F d d (r+h)
    (Γ ⊢[PRAAx] flagComparisons X (p.g*h) d z.blocks h) →
    (Γ ⊢[PRAAx] firstBlock X (p.g*h) d z.blocks x.rank h) →
    (Γ ⊢[PRAAx] steps F G d (x.rank*h) h (succ (monus z.blocks x.rank))) := by
  intro h d r F G tests first
  have dim : Γ ⊢[PRAAx] u ≐ p.g+one+(z.blocks+z.blocks) := by rw [a.size]; exact .eqRefl _
  have iso := a.iso
  rw [a.metric] at iso
  have st := basisTraceGram_symmetric _ _ _ _ a.field.andE₂.andE₁
  have sk := scale_symmetric (natCode N) st
  have pk := scale_positive a.hn st a.field.andE₂.andE₂.andE₂.andE₂
  have start := occurs_of_columns (solve_last first)
  have gram := occurrence_gram a.pos a.hn dim st a.sim.andE₂ a.motion small tests iso start
  have inv := isometry_nonzero (symmetric_positive_nonzero _ _ sk pk)
    (matEq_trans gram (metricGram_id_basis _ _))
  exact reverse_steps (comparisons_from tests small) start inv

#print axioms CellSource.reverse_of_first

end PairedDiscriminants.TraceProgram
end LeanProofs.IPRA.Analysis
