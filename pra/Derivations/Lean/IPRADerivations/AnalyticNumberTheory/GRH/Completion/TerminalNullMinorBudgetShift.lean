import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorBudgetBill
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGridProductScalar
import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.OrderSlack

/-! Recover the advertised shift inequality on the actual mass.
Alternatively the full unrounded slack can pay a raw series coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.RawOrder

export LeanProofs.IPRA.Analysis.GradedExponential.RawOrder
  (budget subst_budget scaled_bound rounded_bound multiplier subst_multiplier multiplier_value
   covered)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.RawOrder

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget

export LeanProofs.IPRA.Analysis.GradedExponential.OrderSlack
  (slack subst_slack remaining subst_remaining apply_slack read_slack covered)

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.MaximalContexts (item)
open MinorSource (records)
open MinorAxis (setup)
open Primes (prime)
local notation "ν" => RationalPrimeValuation.value

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem mass_shift (E V G C m b D I t W w : PTm 1)
    (hp : prime a.p ∈ theory M x) (hb : le b a.N ∈ theory M x)
    (shape : setup (records a.records E V G C m a.Q b) a.records a.Q ∈ theory M x)
    (h : costs a V G C t W (theory M x)) (charge : le (fillingCharge a W V) w ∈ theory M x)
    (rate : rates a D I t (theory M x)) (num : fitsCounts a V (theory M x))
    (hd : le one D ∈ theory M x) (d : PTm 1) :
    let T := records a.records E V G C m a.Q b
    zle (ν a.p (Blend.mass a T) + ZT.ofNat (quo d D)) (ZT.ofNat (a.shift D I d w)) ∈ theory M x := by
  intro T
  have value := mass_price a E V G C m b t W hp h
  have cost := determinant_bound a E V G C m b D I t hb shape rate num
  have ctx := ipra_uses [hp, hd, cost, charge, value]
  exact of_derivation ctx (reserve_value a.p a.J D I d w (detCost a t V) a.cost (Blend.mass a T)
    (fillingCharge a W V) (item ctx 0) (item ctx 1) (item ctx 2) (item ctx 3) (item ctx 4).andE₂)

#print axioms mass_shift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget
