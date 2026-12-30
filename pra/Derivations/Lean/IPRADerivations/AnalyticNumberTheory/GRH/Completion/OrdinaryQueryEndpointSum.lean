import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPlaceBudget
import IPRADerivations.Foundations.GeneratedModels.ScaledSums

/-! # Pay all endpoint errors with a single copy of the loss

An arbitrary named index either has zero weight or is a prime to
which the local estimate applies. Bounded search transfers these
comparisons to the actual sum at a model point. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 46000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra

open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory sum_le_model)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.SumTactics (inst2_add inst2_mul)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open PrimeRemainderHarmonicBound (logNum)
open Products (fact)
open RationalLogarithmRate (primeWeight_at harmonicUpper)
open SignedGammaWindowSelection.Grid (subst_scalarAt)
open TerminalGainPrice (at_variable)
open TerminalGainWeight (mask column log subst_log)
open TerminalOriginalPrimeExponent.SourceData (subst_smallNonsplit)
open TerminalOriginalPrimeLoss (smallNonsplit)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP isP_01 prime_of_isP)

variable (q : Request) (M B L : PTm 1)

private theorem shift_at (t p : PTm 1) : inst2 (Syn.shift t) p (var 0) = t :=
  subst_shift_unary _ _

private theorem mask_at (p : PTm 1) : inst2 mask p (var 0) = isP p := by
  simp only [inst2,mask,↓FactorVector.subst_isP,Syn.subst_var,Matrix.cons_val_zero]

private theorem weight_at (p : PTm 1) :
    inst2 (column B L) p (var 0) = isP p * logNum B (fact L) p := by
  unfold column inst2
  rw [subst_log]
  simp only [subst_scalarAt,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,at_variable,log]

private theorem selection_at (p : PTm 1) :
    let z := sampleSource q M
    inst2 (selectionRow q M) p (var 0) = smallNonsplit z.twist p z.far := by
  simp only [inst2,selectionRow,subst_smallNonsplit,Syn.subst_var,Matrix.cons_val_zero,
    subst_shift_unary]

theorem endpoint_row_paid {Γ : List (Fm PTm 1)} (p : PTm 1)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (hm : Γ ⊢[PRAAx] le one M)
    (far : Γ ⊢[PRAAx] le (sampleSource q M).far (sampleSource q M).exceptionPrime)
    (hb : Γ ⊢[PRAAx] le (cutoffCoordinate*(sampleSource q M).base) B)
    (hl : Γ ⊢[PRAAx] le (B*orderLimit q M) L) :
    let z := sampleSource q M
    Γ ⊢[PRAAx] le (orderScale q M*inst2 (endpointRow q M B L) p (var 0))
      (B*z.rank*inst2 (z.signed.neg*column B L) p (var 0)) := by
  intro z
  dsimp only [endpointRow,z]
  rw [inst2_add,inst2_mul,shift_at,inst2_mul,mask_at,inst2_mul,shift_at,inst2_mul,
    selection_at,primeWeight_at,inst2_mul,weight_at]
  ipra_cases isP_01 p as [no,yes] with [guard,hm,far,hb,hl]
  · ipra_rw [no]
    ipra_le 0
  · ipra_rw [yes]
    have h := endpoint_at q M B L p guard hm far hb hl (prime_of_isP yes)
    ipra_le [harmonicUpper,logNum] sl h

theorem endpoints_paid_through (N : PTm 1) {D : PRAModel} {x : D.V}
    (guard : q.supplyGuard q.tailOrder ∈ theory D x)
    (hm : le one M ∈ theory D x)
    (far : le (sampleSource q M).far (sampleSource q M).exceptionPrime ∈ theory D x)
    (hb : le (cutoffCoordinate*(sampleSource q M).base) B ∈ theory D x)
    (hl : le (B*orderLimit q M) L ∈ theory D x) :
    endpointsPaid q M B L N ∈ theory D x := by
  let z := sampleSource q M
  refine sum_le_model (endpointRow q M B L) (z.signed.neg*column B L) (orderScale q M)
    (B*z.rank) N (var 0) (var 0) ?_
  intro p _
  ipra_derive [guard,hm,far,hb,hl]
  exact endpoint_row_paid q M B L p guard hm far hb hl

theorem all_endpoints_paid {D : PRAModel} {x : D.V}
    (guard : q.supplyGuard q.tailOrder ∈ theory D x)
    (hm : le one M ∈ theory D x)
    (far : le (sampleSource q M).far (sampleSource q M).exceptionPrime ∈ theory D x)
    (hb : le (cutoffCoordinate*(sampleSource q M).base) B ∈ theory D x)
    (hl : le (B*orderLimit q M) L ∈ theory D x) :
    endpointsPaid q M B L (orderLimit q M) ∈ theory D x :=
  endpoints_paid_through q M B L _ guard hm far hb hl

#print axioms endpoint_row_paid
#print axioms endpoints_paid_through
#print axioms all_endpoints_paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
