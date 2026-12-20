import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorBudgetShift

/-! Use the measured mass of the actual records in the raw series
test. Only the residual inequality and a lower order of X are needed. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.MaximalContexts (item)
open MinorSource (records)
open MinorAxis (setup)
open Primes (prime)
open RationalPrimeValuation (nonzero)
local notation "ν" => RationalPrimeValuation.value

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem covered_records (E V G C m b D I t W w : PTm 1)
    (hp : prime a.p ∈ theory M x) (hb : le b a.N ∈ theory M x)
    (shape : setup (records a.records E V G C m a.Q b) a.records a.Q ∈ theory M x)
    (h : costs a V G C t W (theory M x)) (charge : le (fillingCharge a W V) w ∈ theory M x)
    (rate : rates a D I t (theory M x)) (num : fitsCounts a V (theory M x))
    (K d l s q r e y X : PTm 1)
    (scale : TerminalJetExponential.scales a.p D I K ∈ theory M x)
    (degree : (d ≐ D*s+r) ∈ theory M x)
    (order : (D*q+r ≐ (a.p+one)*l + e) ∈ theory M x)
    (raw : remaining (pw a.p a.J) D I l e a.cost w (fee a t W V) y ∈ theory M x)
    (price : (nonzero X ⟶ zle (ZT.ofNat y) (ν a.p X)) ∈ theory M x) :
    let T := records a.records E V G C m a.Q b
    Blend.covers a.p (a.shift D I d w)
      (RationalArithmetic.multiply (RawOrder.multiplier a.p l s q) X) (Blend.mass a T) ∈ theory M x := by
  intro T
  obtain ⟨_,ord,bill⟩ := mass_bill a E V G C m b D I t W w hp hb shape h charge rate num
  have ctx := ipra_uses [hp, scale, ord, bill, degree, order, raw, price]
  exact of_derivation ctx (covered a.p a.J D I K d l s q r e a.cost w (fee a t W V) y
    (Blend.mass a T) X (item ctx 0) (item ctx 1) (item ctx 2) (item ctx 3) (item ctx 4)
    (item ctx 5) (item ctx 6) (item ctx 7))

theorem covered_powers (E V G m b D I t W w : PTm 1)
    (hp : prime a.p ∈ theory M x) (hb : le b a.N ∈ theory M x)
    (shape : setup (records a.records E V G (powers a.p W a.Q b) m a.Q b) a.records a.Q ∈ theory M x)
    (h : orders a V G t (theory M x)) (charge : le (fillingCharge a W V) w ∈ theory M x)
    (rate : rates a D I t (theory M x)) (num : fitsCounts a V (theory M x))
    (K d l s q r e y X : PTm 1)
    (scale : TerminalJetExponential.scales a.p D I K ∈ theory M x)
    (degree : (d ≐ D*s+r) ∈ theory M x)
    (order : (D*q+r ≐ (a.p+one)*l + e) ∈ theory M x)
    (raw : remaining (pw a.p a.J) D I l e a.cost w (fee a t W V) y ∈ theory M x)
    (price : (nonzero X ⟶ zle (ZT.ofNat y) (ν a.p X)) ∈ theory M x) :
    let T := records a.records E V G (powers a.p W a.Q b) m a.Q b
    Blend.covers a.p (a.shift D I d w)
      (RationalArithmetic.multiply (RawOrder.multiplier a.p l s q) X) (Blend.mass a T) ∈ theory M x :=
  covered_records a E V G (powers a.p W a.Q b) m b D I t W w hp hb shape
    (power_costs a E V G m b t W hp shape h) charge rate num K d l s q r e y X
    scale degree order raw price

#print axioms covered_records
#print axioms covered_powers

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget
