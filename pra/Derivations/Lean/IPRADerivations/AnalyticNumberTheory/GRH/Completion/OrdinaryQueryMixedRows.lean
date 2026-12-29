import IPRADerivations.Core.Conjunction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryRadicalRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSlotMixedTests

/-! # Ordinary mixed traces from the radical row test

Keep both marked actions on their original spaces. Rectangular maps
transport the two projectors to a common space for the cut. The guard
supplies the common central kernel and its annihilation properties.
The rows of the mixed operators are a separate arithmetic hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open ModularArithmetic.ColumnFrames.PrimaryFamily (canonical_stable_part radicalGram radicalGram_kills)
open OrdinaryInvolutionQueryRule (Request)
open RationalEqualizerTrace (mixedTests transport)
open RationalProjectedEnergy.Regular (Span complement_product slotComparison slotMixedRows mixedTests_of_slotRows)
open RationalTranslatedRank (tupleTable)
open SpreadRamifiedIndex (RegularWitness)
open SpreadSplit.Bessel (marked markedData)

variable {Γ : List (Fm PTm 1)} (q : Request) (w w' : RegularWitness)

def transportedMark (C D m : PTm 1) :=
  let a := markedProjection q w
  transport C a.maps.projector D m a.span.target

def mixedRadicalRows (A T C D E F m N K : PTm 1) :=
  let a := (markedProjection q w).span
  let b := (markedProjection q w').span
  slotMixedRows Span.actions Span.actions a.q a.p a.d a.f (radicalGram a.q a.d)
    A T C D E F m a.target b.target a.actionCode b.actionCode N K

theorem query_slot_comparison (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) :
    let a := markedProjection q w
    let b := markedProjection q w'
    let e := a.span
    Γ ⊢[PRAAx] slotComparison (a.first.pairCoeff a.second) Span.actions Span.actions
      e.q e.p e.d e.f (a.first.pairArg a.second e.N e.args) a.maps.projector b.maps.projector
      e.target b.span.target e.actionCode b.span.actionCode (radicalGram e.q e.d)
      (tupleTable marked e.q e.d one (markedData e.q e.d)) := by
  intro a b
  let e := querySpan q w.projection.span
  let v := (markedSeeds q w).extend e
  let D := w.projection.first
  let J := w.projection.second
  have fields := query_span_fields q w.projection.span guard
  have hq := fields.andE₁.andE₁
  have hp := fields.andE₂.andE₁
  have central := D.fromSeeds_pair_central J v.W v.j v.Y v.k e.d e.f hq hp
  have idem := D.fromSeeds_product_idempotent J v.W v.j v.Y v.k e.d e.f hq hp
  have kill := complement_product D J e.f hq hp (canonical_stable_part fields.andE₁)
    (canonical_stable_part fields.andE₂) (markedProjector_idempotent e.q e.d)
    (markedProjector_idempotent e.p e.d)
  ipra_rcases a.span.laws hq hp as ⟨_,gs,gp,iso,act⟩
  ipra_rcases b.span.laws hq hp as ⟨_,hs,piv,iso',act'⟩
  have u := a.first.pair_action a.second hq hp gs gp iso act
  have z := b.first.pair_action b.second hq hp hs piv iso' act'
  have rad := (query_marked_radicals q w.projection.span guard).andE₁
  exact ipra_and [hq,hp,central,idem,u,z,kill.andE₁,radicalGram_kills fields.andE₁ rad]

theorem query_mixed_of_radical_rows {A T C D E F m N K : PTm 1}
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (rows : Γ ⊢[PRAAx] mixedRadicalRows q w w' A T C D E F m N K) :
    Γ ⊢[PRAAx] mixedTests A T (transportedMark q w C D m) (transportedMark q w' E F m) m N K :=
  mixedTests_of_slotRows (query_slot_comparison q w w' guard) rows

#print axioms query_slot_comparison
#print axioms query_mixed_of_radical_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
