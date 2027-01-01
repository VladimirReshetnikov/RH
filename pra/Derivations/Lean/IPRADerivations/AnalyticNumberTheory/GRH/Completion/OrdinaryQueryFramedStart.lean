import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftProjectedEnd
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryFramedLift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPrime
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySampledStart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryDyadicPrices

/-! # Sampled lifts on the ordinary translated columns

Use the occupied empty diagram of the computed coset source.
Changing the trace, cut and norm power preserves its single column.
The query guard supplies the source limits, jet clocks and prime.
Use the exact Gaussian scalar and the computed lower width. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 92000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.RationalDoubleCoset (codeRows codeIndex)
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation)
open LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover (Simultaneous)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.Table (cell)
open GaussianWitness (forGrid)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open OrdinaryMovingTrace (Frame rankCount)
open PrimeRemainderAdmissibleRanks (nearRank)
open TerminalLiftBranchCost (accurate targetWidth projected_end)
open TerminalLiftKernel (Program)
open TerminalLiftTuple (count)
open TerminalRateClearing (exact_scale)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal)
open PrincipalSlots (groupSize)
open TerminalGainArchCofinal (level)
open TerminalLiftCredit (Samples adjusted)
open TerminalRateBudget (scale)
open TerminalRateSchedule (price)
open TerminalReferenceGram (blank blank_columns seed_dimensions)
open TerminalTraceGram renaming Data → TraceData

variable (q : Request) (m n e L : PTm 1) (d : TraceData 1)

theorem framed_source (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N) :
    let S := q.movingInputs
    let t := movingOrder q.tailOrder
    let w := framedOrbit q m n e L d
    [q.supplyGuard q.tailOrder] ⊢[PRAAx] (w.sourceWidth ≐ one) ⋏ w.basicData ⋏
      w.sourceShape S t (fieldDiscriminant S) ⋏ w.sourceLimits S t := by
  intro S t w
  have src := q.supply_sources q.tailOrder
  have large : [q.supplyGuard q.tailOrder] ⊢[PRAAx] le (cutoffWithPrincipal S t) cutoffCoordinate :=
    le_trans (le_add_right _ _) Prf.hyp0.andE₂.andE₂
  have orbit := (forGrid m).coset_orbit_data q hN
  have basic := orbit.andE₁
  refine .andI ?_ (.andI ?_ (.andI ?_ ?_))
  · exact (seed_dimensions blank blank_columns).andE₁
  · exact .andI basic.andE₁ (.andI (Common.one_le_succ n) basic.andE₂.andE₂)
  · exact orbit.andE₂.andE₁
  · exact w.seed_limits S t src.andE₁ src.andE₂ large rfl rfl rfl

namespace TranslatedTable

/-- All fields are set by the projection, the sampled chain, the source
selector, the frame, the single jet and the rate reader. -/
private def emptyProgram : Program := ⟨zero,zero,zero,zero,zero,zero,zero,zero,zero⟩

theorem framed_responses {M : PRAModel} {z : M.V} (a : TranslatedTable)
    (demand N b T : PTm 1) (sam : Samples) (g u ε : PTm 2) (f : Frame)
    (gen : Generated M z) (hx : dominatesAt M z (var 0))
    (complete : Simultaneous M z (rankComparison codeRows codeIndex)
      (inst1 (rankCount cutoffCoordinate) (var 0)) b (var 0))
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : q.supplyGuard q.tailOrder ∈ theory M z) :
    let S := q.movingInputs
    let t := movingOrder q.tailOrder
    let D := fieldDiscriminant S
    let out := {d with rows := targetWidth S cutoffCoordinate t}
    let w := framedOrbit q m n e L out
    let fee := price S cutoffCoordinate t (succ m) (level S cutoffCoordinate t D) D demand N
    let d := w.frame.trace
    let x : PTm 1 := var 0
    let p := adjusted S cutoffCoordinate t (succ m) D fee.mesh fee.horizon
    let r := w.selectedRank S t D
    let v := monus d.columns r
    let J := scale p.H v
    let A := a.packets x d r
    let s := TerminalLiftBranchCost.projected S cutoffCoordinate t (succ m) D fee.mesh fee.horizon v ε w.sourceWidth
      d.rows emptyProgram
    let P := sampledFamily w S t D D sam s g u
    (∀ i, lt i d.degree ∈ theory M z → ∀ j, lt j r ∈ theory M z → ∀ h, lt h d.classes ∈ theory M z →
      ∀ τ, lt τ (groupSize x) ∈ theory M z → ∀ l, lt l d.support ∈ theory M z →
        let U := cell A h j
        accurate (framed P f x b) d A T U (entry (cell a.responses h j) τ)
          i j h τ l p.k p.x J (p.E*p.F) p.y ∈ theory M z) →
    a.responseTests M z x (framed P.single f x b) x p d r T := by
  intro S t D out w fee d' x p r v J A s P near
  have supply : [q.supplyGuard q.tailOrder] ⊢[PRAAx] q.supplyGuard q.tailOrder := Prf.hyp0
  have src := q.supply_sources q.tailOrder
  have disc := field_of_supply q q.tailOrder hN
  have clocks := TerminalRateJetPrice.at_price S cutoffCoordinate t (succ m) D demand N
    (query_modulus q) src supply.andE₂.andE₂ supply.andE₂.andE₁ (Common.one_le_succ m)
    (.andI disc.andE₁ disc.andE₂.andE₁)
  have source := framed_source q m n e L out hN
  have orig : [q.supplyGuard q.tailOrder] ⊢[PRAAx] S.leftModulus ≐ num 18480 := by
    rw [show S.leftModulus = num 18480 from query_modulus q]
    exact .eqRefl _
  have cert := prime_of_supply q q.tailOrder (succ m) hN
  have large : [q.supplyGuard q.tailOrder] ⊢[PRAAx] le (cutoffWithPrincipal S t) cutoffCoordinate :=
    le_trans (le_add_right _ _) supply.andE₂.andE₂
  have get : ∀ {φ : Fm PTm 1}, ([q.supplyGuard q.tailOrder] ⊢[PRAAx] φ) → φ ∈ theory M z :=
    fun {_} h => of_derivation (ipra_uses [guard]) h
  have hp := get
    (exact_scale S cutoffCoordinate t (succ m) src.andE₁ src.andE₂
      (le_trans (le_add_right _ _) large) (Common.one_le_succ m)).andE₁
  have paths : le one (count (classRadix f b x) (var 0) (nearRank (inst1 cutoffCoordinate x))) ∈ theory M z :=
    (hx.rank_family.frame_tuples complete hx.cutoff_40 f).2.1
  rw [show inst1 cutoffCoordinate x = cutoffCoordinate from inst1_var _] at paths
  have resp := a.single_tests (b := b) (r := r) (T := T) gen hx complete P f p d' hp
  have fixed : atCutoff p x = p := adjusted_at_query S t (succ m) D fee.mesh fee.horizon
  rw [fixed] at resp
  apply resp
  refine a.sampled_tests w S t D (succ m) D fee.mesh fee.horizon b T sam s g u f d'
    (get src.andE₁) (get src.andE₂) (get large) (get (modulus_six q)) (get (Common.one_le_succ m))
    (get clocks.andE₁) (get clocks.andE₂.andE₁) (get clocks.andE₂.andE₂.andE₂.andE₂)
    (get source.andE₁) (get source.andE₂.andE₁) (get source.andE₂.andE₂.andE₁)
    (get source.andE₂.andE₂.andE₂) ?_
  intro i hi j hj h hh τ hτ l hl
  let F := framed P f x b
  have same : TerminalLiftBranchCost.projected S cutoffCoordinate t (succ m) D fee.mesh fee.horizon v ε
      w.sourceWidth d'.rows F.program = F := rfl
  have endTest := projected_end S cutoffCoordinate t (succ m) D fee.mesh fee.horizon v ε
    w.sourceWidth F.program (classRadix f b x) d' A T (cell A h j)
    (entry (cell a.responses h j) τ) i j h τ l rfl
    (get src.andE₁) (get src.andE₂) (get (modulus_six q)) (get large) (get (Common.one_le_succ m))
    (get clocks.andE₁) (get clocks.andE₂.andE₂.andE₂.andE₂)
    (get orig) (get cert) (get (.eqRefl _))
  dsimp only at endTest
  rw [same] at endTest
  exact endTest paths (near i hi j hj h hh τ hτ l hl)

end TranslatedTable

#print axioms framed_source
#print axioms TranslatedTable.framed_responses

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
