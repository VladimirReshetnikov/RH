import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSlotGeneratorRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSpanPowerPreservation

/-! # A marked model on a regular span

The canonical reader is a retraction and the selected metric is
nonsingular. Preservation of the second factor passes to its
extension, so both structural requirements follow from the span laws. -/

set_option autoImplicit false
set_option maxHeartbeats 1770000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open RationalMatrixAverages (testTables)
open RationalProjectedEnergy (preserves)
open RationalProjectedEnergy.Regular (Span)
open RationalSymmetricFactorization (symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U c D E F : PTm 2}
  {A T K x z w u v : PTm n}

theorem slotModel_of_span (a : Span n)
    (hq : Γ ⊢[PRAAx] le two a.q) (hp : Γ ⊢[PRAAx] le two a.p)
    (t : Γ ⊢[PRAAx] preserves Span.actions T a.N a.target a.actionCode)
    (l : Γ ⊢[PRAAx] testTables U c D E F K x z w u v a.target a.metric A T) :
    Γ ⊢[PRAAx] slotModel U c D E F a.q a.p a.d a.f a.m a.basis a.reader a.target
      a.metric A T K x z w u v := by
  ipra_obtain ⟨_,gs,gp,_,_⟩ := a.laws hq hp
  have nz := symmetric_positive_nonzero a.metric a.target gs gp
  exact .andI (.andI a.reader_left (.andI nz l)) (a.preserves_ambient hq hp t)

#print axioms slotModel_of_span

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
