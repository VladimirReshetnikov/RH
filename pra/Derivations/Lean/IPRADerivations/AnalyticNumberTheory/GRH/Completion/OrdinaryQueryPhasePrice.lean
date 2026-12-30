import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.GeneralRankHalfThresholdComparison
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMultiplierSaving
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPhaseRanks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryWeightedInputs
import IPRADerivations.Foundations.SignedCeilingDeductions

/-! # A prime budget at the actual phase rank

Use the clearing power as the degree. The two index rounding units and
the single ceiling unit are paid just once per selected prime. The loss
receives the full step count for dimension v, and both pooled deductions
are retained in addition to the charge for all v columns. -/

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 64000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.Foundations.SignedFloor (leastRow_deductions)
open GammaEulerMesh (factorial_positive)
open GradedExponential (comparison_of_index_general discounted_leastRow_comparison_general
  selected_leastRow_comparison_general)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open Primes (prime)
open RationalGaussianEmbedding (scalarOne)
open RationalLogarithmRate (lowerMeshDen_positive)
open RationalMeasuredLattice (unit_multiplier_le)
open RationalPrimeValuation (value)
open SpreadSelectionCount (stepCount)
open TerminalDeterminantProduct (inactive_index index_lower levelTerm principal threshold_on threshold_off)
open TerminalIndexTable (row)
open TerminalOriginalPrimeLoss (smallNonsplit)
open private NormPair.unit_nonnegative from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryInactiveSample
open private gain_decomposition from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryUnitCredit
open private small_bit chosen_guards from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalPrimeLossAllRows

variable {Γ : List (Fm PTm 1)} (q : Request) (r v M p : PTm 1)

def rankAllowance :=
  let z := sampleSource q M
  let P := samplePower q
  orderScale q M*(z.rank*r*z.lifts*inst2 (principal z) p (var 0) +
    (two*P*r*z.lifts+num 3)*smallNonsplit z.twist p z.far)

def rankDiscount :=
  let z := sampleSource q M
  let P := samplePower q
  let t := stepCount v one z.baseLogNum z.baseLogDen
  orderScale q M*(v*(auxiliaryRank cutoffCoordinate+z.rank)*enlargedCharge q one p +
    P*r*levelTerm z p) + z.rank*(r+num 18*t)*inst2 z.signed.neg p (var 0)

def pooledDeduction (q : Request) (r v p : PTm 1) :=
  let P := samplePower q
  let d := (clearingPair q r v P scalarOne scalarOne).factors.error q
  P*d.copies*d.exponent*val p d.order + quo (P*d.remainder) (pw two p)

theorem ranked_order_bound (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) (hp : Γ ⊢[PRAAx] prime p)
    (rv : Γ ⊢[PRAAx] le r v) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (orderScale q M) *
      (requiredOrder q r v (samplePower q) M p + ZT.ofNat (pooledDeduction q r v p)) +
      ZT.ofNat (rankDiscount q r v M p)) (ZT.ofNat (rankAllowance q r M p)) := by
  let z := sampleSource q M
  let P := samplePower q
  let t := stepCount v one z.baseLogNum z.baseLogDen
  let i := row z P (t*one) p (var 0)
  let R := auxiliaryRank cutoffCoordinate+z.rank
  let d := (clearingPair q r v P scalarOne scalarOne).factors.error q
  let a := inst2 (principal z) p (var 0)
  let b := inst2 z.signed.neg p (var 0)
  let c := smallNonsplit z.twist p z.far
  let s := enlargedCharge q one p
  have hD : Γ ⊢[PRAAx] le one (pw two p) := pw_one_le Common.one_le_two p
  have hL : Γ ⊢[PRAAx] le one z.lifts := pw_one_le Common.one_le_two _
  have hP : Γ ⊢[PRAAx] le one P := Common.one_le_succ _
  have hd : Γ ⊢[PRAAx] le one z.baseLogDen := lowerMeshDen_positive _ _
  have power := sample_power_eq q (sample_rank_positive q M guard)
  have far : Γ ⊢[PRAAx] le z.far z.exceptionPrime :=
    ((prime_of_supply q q.tailOrder one hN).impI.ofNil.impE guard).andE₂.andE₂.andE₂.andE₁
  have unit := NormPair.unit_nonnegative (Γ := Γ) (principalData q q.tailOrder one) p
  have charge := charge_degree q P p hp
  unfold requiredOrder
  rw [orders_at]
  refine leastRow_deductions (orderScale q M) (rankDiscount q r v M p) (rankAllowance q r M p)
    P d.copies d.exponent (val p d.order) d.remainder hD hL hP ?_
  refine comparison_of_index_general (r := r) (v := v) (R := R) (P := P) (L := z.lifts)
    (s := s) (J := levelTerm z p) (a := a) (index_lower z p P t hd power) ?_
  ipra_rcases small_bit z.twist p z.far as off | on with [hL,hP,hD,hd,rv,unit,power,charge,far]
  · have loss := (inactive_index z p P t hd off).andE₁
    exact discounted_leastRow_comparison_general r v P z.rank i zero zero a b s (levelTerm z p)
      R _ c hL hP hD unit power loss (threshold_off z p off) charge
  have hi := (chosen_guards _ _ _ on).andE₂
  have other : _ ⊢[PRAAx] levelTerm z p ≐ zero :=
    mul_eq_zero_of_left (eqb_of_ne (Common.ne_of_lt (le_trans hi far)))
  exact selected_leastRow_comparison_general z.rank i zero zero R s (levelTerm z p) b c
    hL (Common.one_le_mul _ _ hd hd) (factorial_positive z.far) hD hP rv unit power charge
    on other (gain_decomposition z p hi) (threshold_on z p on)

theorem GaussianWitness.phase_price (u : GaussianWitness) (q : Request) {p : PTm 1}
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) (hp : Γ ⊢[PRAAx] prime p)
    (hi : Γ ⊢[PRAAx] lt p (principalData q q.tailOrder one).far) :
    let s := q.movingInputs
    let t := movingOrder q.tailOrder
    let D := fieldDiscriminant s
    let w := u.phaseOrbit q
    let r := w.selectedRank s t D
    let v := w.frame.trace.columns
    Γ ⊢[PRAAx] zle (ZT.ofNat (orderScale q w.M) *
      (value p (u.phaseMultiplier q (samplePower q)) + ZT.ofNat (pooledDeduction q r v p)) +
      ZT.ofNat (rankDiscount q r v w.M p)) (ZT.ofNat (rankAllowance q r w.M p)) := by
  intro s t D w r v
  let P := samplePower q
  have dims := (u.phase_lift_ranks q hN).impI.ofNil.impE guard
  have rv : Γ ⊢[PRAAx] le r v := dims.andE₁.andE₂.andE₂.andE₂.andE₁
  have upper : Γ ⊢[PRAAx] zle (value p (u.phaseMultiplier q P)) (requiredOrder q r v P w.M p) :=
    unit_multiplier_le (sampleOrders q r v P w.M) P _ hp hi dims.andE₂
      ((u.phase_divisor_one q hN).impI.ofNil.impE guard)
  ipra_zle [P] zsl (ranked_order_bound q r v w.M p hN guard hp rv) + 𝔞 (orderScale q w.M)*zsl upper

#print axioms ranked_order_bound
#print axioms GaussianWitness.phase_price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
