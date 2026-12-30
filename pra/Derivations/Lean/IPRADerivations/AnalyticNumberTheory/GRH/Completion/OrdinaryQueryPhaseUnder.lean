import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.GeneralRankSignedPrimeOrderBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPhasePrice

/-! # A real bound for the phase multiplier

At the clearing power, the upper and lower harmonic sums suffice to
bound the rational multiplier. The lower sum includes both pooled
deductions at every prime below the far cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 64000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.IntOrder (zabs)
open GeneralRankSignedPrimeOrderBudget (allowanceRowGeneral allowanceRowGeneral_at
  discountRowGeneral discountRowGeneral_at)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open Products (fact)
open RationalGaussianEmbedding (scalarOne)
open RationalLogarithmRate (under)
open RationalMeasuredLattice (adjustedOrders)
open RationalPrimeValuation (value prescribed prescribed_at)
open RationalSupMetric (numeratorOf denominatorOf)
open SignedPrimeCeilingAndMultiModulusBounds (under_prescribed_of_row_bounds)
open SpreadSelectionCount (stepCount)
open TerminalDeterminantProduct (principal levelTerm)
open TerminalGainWeight (column mask)
open TerminalOriginalPrimeExponent.SourceData (subst_smallNonsplit)

variable (q : Request) (r v M p : PTm 1)

def rankedAllowanceRow :=
  let z := sampleSource q M
  allowanceRowGeneral (orderScale q M) r (samplePower q) z.rank z.lifts
    (principal z) (selectionRow q M)

def pooledRow :=
  let P := samplePower q
  let d := (clearingPair q r v P scalarOne scalarOne).factors.error q
  Syn.shift (P*d.copies*d.exponent)*val (var 0) (Syn.shift d.order) +
    quo (Syn.shift (P*d.remainder)) (pw two (var 0))

def rankedDiscountRow :=
  let z := sampleSource q M
  let t := stepCount v one z.baseLogNum z.baseLogDen
  discountRowGeneral (orderScale q M) r v (samplePower q) z.rank
    (auxiliaryRank cutoffCoordinate+z.rank) t z.exceptionPrime (two*z.lifts*z.placeCount*z.base)
    (chargeBody q one) z.signed.neg + Syn.shift (orderScale q M)*pooledRow q r v

theorem ranked_allowance_at :
    inst2 (rankedAllowanceRow q r M) p (var 0) = rankAllowance q r M p := by
  dsimp only [rankedAllowanceRow]
  rw [allowanceRowGeneral_at]
  simp only [rankAllowance,selectionRow,inst2,subst_smallNonsplit,Syn.subst_var,
    Matrix.cons_val_zero,subst_shift_unary]

theorem pooled_at :
    inst2 (pooledRow q r v) p (var 0) = pooledDeduction q r v p := by
  simp only [pooledRow,pooledDeduction,inst2,PTm.subst_add,PTm.subst_mul,↓Valuation.subst_val,
    quo,pw,subst_ap2,subst_shift_unary,Syn.subst_var,Matrix.cons_val_zero,
    two,one,PTm.subst_succ,PTm.subst_zero]

theorem ranked_discount_at :
    inst2 (rankedDiscountRow q r v M) p (var 0) =
      rankDiscount q r v M p + orderScale q M*pooledDeduction q r v p := by
  dsimp only [rankedDiscountRow]
  rw [SumTactics.inst2_add,SumTactics.inst2_mul,discountRowGeneral_at,pooled_at,charge_at]
  simp only [rankDiscount,levelTerm,inst2,subst_shift_unary]

def rankedPrice (B L N : PTm 1) : ZT 1 :=
  let a := rankedAllowanceRow q r M
  let b := rankedDiscountRow q r v M
  ⟨B*ap2 (sumF (a*column B L)) N (var 0) + fact L*ap2 (sumF (a*mask)) N (var 0),
    B*ap2 (sumF (b*column B L)) N (var 0)⟩

theorem GaussianWitness.phase_multiplier_under {D : PRAModel} {x : D.V} (u : GaussianWitness)
    (q : Request) (B L : PTm 1) (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : q.supplyGuard q.tailOrder ∈ theory D x) (hB : le one B ∈ theory D x)
    (hL : le (B*(principalData q q.tailOrder one).far) L ∈ theory D x) :
    let s := q.movingInputs
    let w := u.phaseOrbit q
    let r := w.selectedRank s (movingOrder q.tailOrder) (fieldDiscriminant s)
    let v := w.frame.trace.columns
    let N := (principalData q q.tailOrder one).far
    let X := u.phaseMultiplier q (samplePower q)
    under (zabs (numeratorOf X)) (denominatorOf X) (orderScale q w.M*(B*fact L))
      (rankedPrice q r v w.M B L N) ∈ theory D x := by
  intro s w r v N X
  let P := samplePower q
  let Y := w.selectedW s (movingOrder q.tailOrder) (fieldDiscriminant s)
  let f := adjustedOrders (sampleOrders q r v P w.M) Y w.maps.rows r scalarOne P
  refine under_prescribed_of_row_bounds f (rankedAllowanceRow q r w.M)
    (rankedDiscountRow q r v w.M) B L (orderScale q w.M) N
    (of_derivation .nil (order_scale_positive q w.M)) hB hL ?_
  intro p hi
  ipra_derive [guard,hi]
  ipra_enter [hp] with [guard,hi]
  rw [ranked_discount_at,ranked_allowance_at]
  have paid : _ ⊢[PRAAx] zle (ZT.ofNat (orderScale q w.M) *
      (value p (prescribed f (var 0) N) + ZT.ofNat (pooledDeduction q r v p)) +
      ZT.ofNat (rankDiscount q r v w.M p)) (ZT.ofNat (rankAllowance q r w.M p)) :=
    u.phase_price q hN guard hp hi
  have read := prescribed_at f (var 0) N hp hi
  ipra_zle zsl paid with 𝔞 (orderScale q w.M)*ZT.toZ_eq read

#print axioms ranked_allowance_at
#print axioms pooled_at
#print axioms ranked_discount_at
#print axioms GaussianWitness.phase_multiplier_under

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
