import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalSignedPrimeBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryOrderBound

/-! # Sum the order comparisons at the actual prime weights

Both terms use the same sampling horizon. Apply the upper harmonic
endpoint to the allowance and the lower endpoint to every discount. -/

set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 50000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GradedExponential (comparison_of_index)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open RationalLogarithmRate (lowerMeshDen_positive primeLowerWeight primeWeight primeSignedPrices signed_prime_budget)
open SpreadSelectionCount (stepCount)
open TerminalDeterminantProduct (index_lower levelTerm principal)
open TerminalOriginalPrimeExponent.SourceData (subst_smallNonsplit)
open TerminalOriginalPrimeLoss (smallNonsplit)

variable (q : Request) (M : PTm 1)

def selectionRow :=
  let z := sampleSource q M
  smallNonsplit (Syn.shift z.twist) (var 0) (Syn.shift z.far)

def orderSteps :=
  let z := sampleSource q M
  stepCount one one z.baseLogNum z.baseLogDen

def allowanceRow :=
  let z := sampleSource q M
  Syn.shift (orderScale q M)*(Syn.shift (z.rank*z.lifts)*principal z +
    Syn.shift (two*samplePower q*z.lifts+num 3)*selectionRow q M)

def discountRow :=
  let z := sampleSource q M
  let J := eqb (var 0) (Syn.shift z.exceptionPrime)*Syn.shift (two*z.lifts*z.placeCount*z.base)
  Syn.shift (orderScale q M)*(Syn.shift (auxiliaryRank cutoffCoordinate+z.rank)*chargeBody q one+
    Syn.shift (samplePower q)*J)+Syn.shift (z.rank*(one+num 18*orderSteps q M))*z.signed.neg

theorem allowance_at (p : PTm 1) :
    let z := sampleSource q M
    inst2 (allowanceRow q M) p (var 0) = orderScale q M*(z.rank*z.lifts*inst2 (principal z) p (var 0)+
      (two*samplePower q*z.lifts+num 3)*smallNonsplit z.twist p z.far) := by
  simp only [inst2,allowanceRow,selectionRow,PTm.subst_mul,PTm.subst_add,subst_smallNonsplit,
    Syn.subst_var,Matrix.cons_val_zero,subst_shift_unary]

theorem discount_at (p : PTm 1) :
    let z := sampleSource q M
    inst2 (discountRow q M) p (var 0) = orderScale q M*
      ((auxiliaryRank cutoffCoordinate+z.rank)*enlargedCharge q one p+samplePower q*levelTerm z p)+
      z.rank*(one+num 18*orderSteps q M)*inst2 z.signed.neg p (var 0) := by
  have h : Syn.subst ![p,var 0] (chargeBody q one) = enlargedCharge q one p := charge_at q one p
  simp only [inst2,discountRow,PTm.subst_mul,PTm.subst_add,subst_eqb,Syn.subst_var,
    Matrix.cons_val_zero,subst_shift_unary,h,levelTerm]

theorem order_row_bound {Γ : List (Fm PTm 1)} (p : PTm 1)
    (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hk : Γ ⊢[PRAAx] le one (sampleSource q M).rank)
    (far : Γ ⊢[PRAAx] le (sampleSource q M).far (sampleSource q M).exceptionPrime) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (orderScale q M)*sampleUnit q M p+
      ZT.ofNat (inst2 (discountRow q M) p (var 0))) (ZT.ofNat (inst2 (allowanceRow q M) p (var 0))) := by
  let z := sampleSource q M
  have hd : Γ ⊢[PRAAx] le one z.baseLogDen := lowerMeshDen_positive _ _
  have index := index_lower z p (samplePower q) (orderSteps q M) hd (sample_power_eq q hk)
  have h := sample_order_bound q M p hp hk far
  dsimp only [orderDiscount,orderAllowance] at h
  rw [discount_at,allowance_at]
  exact comparison_of_index index h

def orderTotal (B L N : PTm 1) : ZT 1 :=
  ⟨ap2 (sumF (allowanceRow q M*primeWeight B L)) N (var 0),
    ap2 (sumF (discountRow q M*primeLowerWeight B L)) N (var 0)⟩

theorem order_total_bound {D : PRAModel} {x : D.V} (B L N : PTm 1)
    (hk : le one (sampleSource q M).rank ∈ theory D x)
    (far : le (sampleSource q M).far (sampleSource q M).exceptionPrime ∈ theory D x) :
    let f := sampleOrders q one one (samplePower q) M
    zle (ZT.ofNat (orderScale q M)*(primeSignedPrices f B L).sum N (var 0))
      (orderTotal q M B L N) ∈ theory D x := by
  intro f
  have h := signed_prime_budget (M := D) (x := x) f (allowanceRow q M) (discountRow q M)
    B L (orderScale q M) N (by
      intro p _
      ipra_derive [hk,far]
      exact .impI (order_row_bound q M p Prf.hyp0 hk.wk far.wk))
  ipra_derive [h]
  ipra_zle [orderTotal] zsl h

#print axioms allowance_at
#print axioms discount_at
#print axioms order_row_bound
#print axioms order_total_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
