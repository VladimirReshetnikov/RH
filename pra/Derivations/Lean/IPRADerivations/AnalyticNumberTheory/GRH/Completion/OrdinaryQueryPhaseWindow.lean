import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalColumnRates
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPhasePlaces
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrincipalWeightedCutoff

/-! # The remaining window for the phase multiplier

The weighted cutoff uses the actual rank and step count. It removes
the same primes from the principal sum and the loss. Every term of
the projector and pooled deductions keeps the original weight. -/

set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 62500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra

open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.IntOrder (zabs)
open GammaEulerMesh (factorial_positive)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderCofinalPlaces (totalPlaceCount)
open Products (fact)
open RationalLogarithmRate (lowerMeshDen_positive under under_drop_factor)
open RationalSupMetric (numeratorOf denominatorOf)
open SpreadSelectionCount (stepCount)
open TerminalDeterminantProduct (cofinal_margin cutoffColumn weighted_cutoff_total)
open TerminalGainCofinalPlaces (fibre_read)
open TerminalGainPrice (at_variable)
open TerminalGainWeight (column)
open TerminalStandardTail (valid)

variable {Γ : List (Fm PTm 1)} (q : Request) (r v M B L : PTm 1)

def phaseWindow :=
  let z := sampleSource q M
  let t := stepCount v one z.baseLogNum z.baseLogDen
  cutoffColumn z (totalPlaceCount cutoffCoordinate)
    (orderScale q M*r*z.lifts) (num 18*t) (column B L)

def windowPrice :=
  let N := (sampleSource q M).far
  phasePlaces q r v M B L N (phaseWindow q r v M B L)

theorem sample_source_valid (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) :
    Γ ⊢[PRAAx] valid (sampleSource q M) (var 0) := by
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  have src := (q.supply_sources q.tailOrder).impI.ofNil.impE guard
  have high := (q.supply_large q.tailOrder).impI.ofNil.impE guard
  have ok := (cofinal_margin s cutoffCoordinate t one (fieldPrime s t)
    src.andE₁ src.andE₂ high (le_refl _)).andE₁
  simp only [valid,at_variable] at ok ⊢
  ipra_rcases ok as ⟨hq,hx,hN,hb,div,_⟩
  exact .andI hq (.andI hx (.andI hN (.andI hb (.andI div (lowerMeshDen_positive _ _)))))

theorem phase_places_le_window (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) :
    let z := sampleSource q M
    Γ ⊢[PRAAx] zle (phasePlaces q r v M B L z.far (column B L)) (windowPrice q r v M B L) := by
  intro z
  let t := stepCount v one z.baseLogNum z.baseLogDen
  let x := cutoffCoordinate
  let g := orderScale q M*r*z.lifts
  let d := num 18*t
  have hq : Γ ⊢[PRAAx] le two q.movingInputs.leftModulus := by rw [query_modulus q]; ipra_le!
  have cut := weighted_cutoff_total z z.far (totalPlaceCount x) g d B L (var 0)
    (sample_source_valid q M guard)
  simp only [at_variable] at cut
  have paid := cut hq (fibre_read q.movingInputs.leftModulus x)
  ipra_zle [windowPrice,phasePlaces,phaseWindow,unitLoss,g,d,t,x,z] 𝔞 z.rank*sl paid

theorem ranked_price_le_window (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (hr : Γ ⊢[PRAAx] le one r)
    (paid : Γ ⊢[PRAAx] endpointsPaid q M B L (sampleSource q M).far) :
    Γ ⊢[PRAAx] zle (rankedPrice q r v M B L (sampleSource q M).far)
      (ZT.ofNat B*windowPrice q r v M B L) := by
  have first := ranked_price_le_places q r v M B L _ hr paid
  have second := phase_places_le_window q r v M B L guard
  ipra_zle zsl first + 𝔞 B*zsl second

theorem GaussianWitness.phase_multiplier_window {D : PRAModel} {x : D.V} (u : GaussianWitness)
    (q : Request) (B L : PTm 1) (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : q.supplyGuard q.tailOrder ∈ theory D x)
    (hB : le one B ∈ theory D x)
    (mesh : le (cutoffCoordinate*(principalData q q.tailOrder one).base) B ∈ theory D x)
    (hl : le (B*orderLimit q (u.phaseOrbit q).M) L ∈ theory D x) :
    let s := q.movingInputs
    let w := u.phaseOrbit q
    let r := w.selectedRank s (movingOrder q.tailOrder) (fieldDiscriminant s)
    let v := w.frame.trace.columns
    let X := u.phaseMultiplier q (samplePower q)
    under (zabs (numeratorOf X)) (denominatorOf X) (orderScale q w.M*fact L)
      (windowPrice q r v w.M B L) ∈ theory D x := by
  intro s w r v X
  let z := sampleSource q w.M
  have ranks := u.phase_ranks q (samplePower q) hN guard (of_derivation .nil (Common.one_le_succ _))
  have hr : le one r ∈ theory D x := ranks.1
  have hm : le one w.M ∈ theory D x := ranks.2.2.2.2
  have far : le z.far z.exceptionPrime ∈ theory D x := by
    ipra_derive [guard]
    exact ((prime_of_supply q q.tailOrder one hN).impI.ofNil.impE guard).andE₂.andE₂.andE₂.andE₁
  have hL : le (B*z.far) L ∈ theory D x := by
    ipra_derive [far,hl]
    exact le_trans (mul_le_mul_left B (le_trans far (le_succ_self _))) hl
  have paid := endpoints_paid_through q w.M B L z.far guard hm far mesh hl
  have rate := u.phase_multiplier_under q B L hN guard hB hL
  ipra_derive [guard,hr,paid,hB,rate]
  have cmp := ranked_price_le_window q r v w.M B L guard hr paid
  exact under_drop_factor (order_scale_positive q w.M) hB (factorial_positive L) rate cmp

#print axioms sample_source_valid
#print axioms phase_places_le_window
#print axioms ranked_price_le_window
#print axioms GaussianWitness.phase_multiplier_window

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
