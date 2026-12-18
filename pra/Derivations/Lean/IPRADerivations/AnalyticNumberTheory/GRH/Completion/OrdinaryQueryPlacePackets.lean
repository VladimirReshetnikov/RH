import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPlaceFunctions
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitGreenPackets

/-! # Orthogonal packets supply both tests of an ordinary place function -/

set_option autoImplicit false
set_option maxHeartbeats 740000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.RationalMatrixFamilies (rowBody)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple (total total_pos)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open PrimeRemainderAdmissibleRanks (nearRank)
open SpreadBesselScale (sourceRank)
open SpreadLinkChosenPrime (rank)
open SpreadRamifiedIndex (RegularWitness)
open SpreadSplit (LabelPackets)
open SpreadSplit.Labels.Primitive (rootTest)

structure PlacePackets where
  allowed : LabelPackets 1
  marked : LabelPackets 1

namespace PlacePackets

variable (v w : PlacePackets) (r : Request)

def functions (p d : PTm 1) : PlaceFunctions :=
  let m := total p d one
  ⟨rowBody, rowBody, v.allowed.arguments m, v.marked.arguments m⟩

def tests (p d : PTm 1) :=
  let x := cutoffCoordinate
  let ρ := rank (nearRank x)
  let k := sourceRank x
  let M := rootModulus r.movingInputs x
  let m := total p d one
  v.allowed.tests one p ρ k M m ⋏
    v.marked.tests (rootTest WordField.evaluation) p ρ k M m

theorem function_tests {Γ : List (Fm PTm 1)} {p d : PTm 1}
    (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] v.tests r p d) :
    Γ ⊢[PRAAx] (v.functions p d).tests r p d :=
  .andI (v.allowed.allowed_budget (total_pos d one hp) h.andE₁)
    (v.marked.primitive_budget (total_pos d one hp) h.andE₂)

def projectors (a : RegularWitness) : PlacePair :=
  let e := querySpan r a.projection.span
  (v.functions e.q e.d).projectors (w.functions e.p e.d) r a

theorem both (a : RegularWitness) (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    let e := querySpan r a.projection.span
    let Γ := [r.supplyGuard r.tailOrder]
    (Γ ⊢[PRAAx] v.tests r e.q e.d) → (Γ ⊢[PRAAx] w.tests r e.p e.d) →
    (Γ ⊢[PRAAx] (v.projectors w r a).tests r a) := by
  intro e Γ left right
  have fields := query_fields r a hN
  exact PlaceFunctions.both (v.functions e.q e.d) (w.functions e.p e.d) r a hN (v.function_tests r fields.andE₁.andE₁ left)
    (w.function_tests r fields.andE₂.andE₁ right)

#print axioms function_tests
#print axioms both

end PlacePackets
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
