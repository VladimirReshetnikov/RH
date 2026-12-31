import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryMarkedProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexRegularCharacters
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSlotTraceComparison
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelActionDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTensorComplementTest

/-! # Restricted determinants with stable ambient factors

Each prime has its own ambient matrix, common to both regular actions.
Keep the canonical marked factors. The slot comparison still tests the
same translated marked packet, with the number of powers computed on
the new projected span. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open ModularArithmetic.ColumnFrames.PrimaryFamily (canonical_stable_part)
open OrdinaryInvolutionQueryRule (Request)
open RationalArgmin (rationalEq)
open RationalIndependentColumns (idempotent)
open RationalProjectedEnergy.Regular (Span complement_product_of_stable slotTraces slotTraces_span
  rows_of_slotTraces)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalTensorPower (stable stable_id span_projector)
open RationalTranslatedRank (tupleTable)
open SpreadRamifiedIndex (RegularWitness RegularProjection)
open SpreadSplit.Bessel (marked markedData)

variable {Γ : List (Fm PTm 1)} (q : Request) (w w' : RegularWitness)

theorem markedProjector_idempotent (p d : PTm 1) :
    Γ ⊢[PRAAx] idempotent (markedProjector p d) (Tuple.total p d one) :=
  (span_projector (tupleTable marked p d one (markedData p d)) _ _).andE₁

def stableMarkedSeeds (A B : PTm 1) : SeedPair :=
  let marks := markedPlaces q w
  let v := { marks with leftAllowed := A, rightAllowed := B }
  v.seeds q w

def stableMarkedProjection (A B : PTm 1) : RegularProjection :=
  let v := (stableMarkedSeeds q w A B).extend (querySpan q w.projection.span)
  (projected q (withSeeds q w v)).projection

theorem query_stable_determinants {A B : PTm 1} (H K : PTm 2) (i j x y : PTm 1)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (hA : let e := querySpan q w.projection.span
          Γ ⊢[PRAAx] stable A e.q e.d one)
    (hB : let e := querySpan q w.projection.span
          Γ ⊢[PRAAx] stable B e.p e.d one)
    (compare : let a := stableMarkedProjection q w A B
               let b := stableMarkedProjection q w' A B
               let e := a.span
               Γ ⊢[PRAAx] slotTraces Span.actions Span.actions e.q e.p e.d e.f
                 (tupleTable marked e.q e.d one (markedData e.q e.d))
                 (a.testOperator H i x) (b.testOperator K j y)
                 e.target b.span.target e.actionCode b.span.actionCode a.columns) :
    let a := stableMarkedProjection q w A B
    let b := stableMarkedProjection q w' A B
    Γ ⊢[PRAAx] a.columns ≐ b.columns ⋏
      rationalEq (determinant (a.projectedTest H i x) a.columns)
        (determinant (b.projectedTest K j y) b.columns) := by
  intro a b
  let e := querySpan q w.projection.span
  let v := (stableMarkedSeeds q w A B).extend e
  let D := w.projection.first
  let J := w.projection.second
  have fields := query_span_fields q w.projection.span guard
  have hq := fields.andE₁.andE₁
  have hp := fields.andE₂.andE₁
  have central := D.fromSeeds_pair_central J v.W v.j v.Y v.k e.d e.f hq hp
  have idem := D.fromSeeds_product_idempotent J v.W v.j v.Y v.k e.d e.f hq hp
  have kill := complement_product_of_stable D J e.f hq hp hA hB
    (canonical_stable_part fields.andE₁) (canonical_stable_part fields.andE₂)
    (markedProjector_idempotent e.q e.d) (markedProjector_idempotent e.p e.d)
  ipra_rcases a.span.laws hq hp as ⟨_,gs,gp,iso,act⟩
  ipra_rcases b.span.laws hq hp as ⟨_,hs,piv,iso',act'⟩
  have first := a.span.operator_preserves H i x hq hp
  have second := b.span.operator_preserves K j y hq hp
  exact a.first.determinant_of_pair_rows a.second (d := e.d) (f := e.f) hq hp central idem kill.andE₁
    gs gp iso act first hs piv iso' act' second (rows_of_slotTraces hq hp (slotTraces_span compare))

def markedProjection : RegularProjection :=
  let v := (markedSeeds q w).extend (querySpan q w.projection.span)
  (projected q (withSeeds q w v)).projection

theorem query_marked_determinants (H K : PTm 2) (i j x y : PTm 1)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (compare : let a := markedProjection q w
               let b := markedProjection q w'
               let e := a.span
               Γ ⊢[PRAAx] slotTraces Span.actions Span.actions e.q e.p e.d e.f
                 (tupleTable marked e.q e.d one (markedData e.q e.d))
                 (a.testOperator H i x) (b.testOperator K j y)
                 e.target b.span.target e.actionCode b.span.actionCode a.columns) :
    let a := markedProjection q w
    let b := markedProjection q w'
    Γ ⊢[PRAAx] a.columns ≐ b.columns ⋏
      rationalEq (determinant (a.projectedTest H i x) a.columns)
        (determinant (b.projectedTest K j y) b.columns) := by
  let e := querySpan q w.projection.span
  have h := query_span_fields q w.projection.span guard
  exact query_stable_determinants q w w' H K i j x y guard
    (stable_id h.andE₁.andE₁ e.d one) (stable_id h.andE₂.andE₁ e.d one) compare

#print axioms query_stable_determinants
#print axioms markedProjector_idempotent
#print axioms query_marked_determinants

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
