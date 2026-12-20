import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRawOrderContract

/-! Test the contracted scalar by the cost of each raw monomial. No common replay table is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open RationalPrimeValuation (nonzero)
open RationalDeterminantPrimeIntegral (integral)
open Primes (prime)
open TerminalJetChain (second)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def paidPolynomial (T u : PTm 1) (Y : PTm 2) (Ω : Set (Fm PTm 1)) : Prop :=
  ∃ (R L : PTm 1) (B E : PTm 2),
    (∀ i : PTm 1, lt i (size a) ∈ Ω →
      (inst2 Y i (var 0) ≐
        RationalFiniteFubini.row (second B (powers a.Q (side a) R E)) i L (var 0)) ∈ Ω) ∧
    (∀ j : PTm 1, lt j L ∈ Ω →
      covers a.p u (inst2 B j (var 0)) (mass a T) ∈ Ω)

theorem weighted_integral (T P b l u : PTm 1) (Y : PTm 2)
    (hp : prime a.p ∈ theory M x) (nz : nonzero (mass a T) ∈ theory M x)
    (data : paidPolynomial a T u Y (theory M x)) :
    integral a.p (RationalFiniteSum.sum
      (blendBody (coefficients a T P b l (pw a.p u)) Y) (size a) (var 0)) ∈ theory M x := by
  obtain ⟨R,L,B,E,eval,paid⟩ := data
  let W := coefficients a T P b l (pw a.p u)
  let A := powers a.Q (side a) R E
  refine RationalKernel.integral_of_weighted_columns W B A a.p (size a) L (var 0) hp
    (weighted_sum W Y B A (size a) L (var 0) eval) ?_
  intro j hj
  exact of_derivation (ipra_uses [hp, nz, paid j hj])
    (charged_moment a T P b l u R _ j E Prf.hyp0 Prf.hyp1 Prf.hyp2)

#print axioms weighted_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
