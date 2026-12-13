import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRawOrderContract

/-! Test the contracted scalar by the cost of each raw monomial. No common replay table is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open RationalPrimeValuation (nonzero)
open RationalDeterminantPrimeIntegral (integral)
open Primes (prime)
open TerminalJetChain (second)
open RationalFiniteFubini (rowFirst columnFirst row_sum_at column_sum_at columnSumBody)
open RationalDeterminantPrimeIntegral (integralTerms integral_sum subst_integral)
open private integral_congr from IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def paidPolynomial (T u : PTm 1) (Y : PTm 2) (Ω : Set (Fm PTm 1)) : Prop :=
  ∃ (R L : PTm 1) (B E : PTm 2),
    (∀ i : PTm 1, lt i (size a) ∈ Ω →
      (inst2 Y i (var 0) ≐
        RationalFiniteFubini.row (second B (powers a.Q (side a) R E)) i L (var 0)) ∈ Ω) ∧
    (∀ j : PTm 1, lt j L ∈ Ω →
      covers a.p u (inst2 B j (var 0)) (mass a T) ∈ Ω)

theorem weighted_integral (g : Generated M x) (T P b l u : PTm 1) (Y : PTm 2)
    (hp : prime a.p ∈ theory M x) (nz : nonzero (mass a T) ∈ theory M x)
    (data : paidPolynomial a T u Y (theory M x)) :
    integral a.p (RationalFiniteSum.sum
      (blendBody (coefficients a T P b l (pw a.p u)) Y) (size a) (var 0)) ∈ theory M x := by
  obtain ⟨R,L,B,E,eval,paid⟩ := data
  let W := coefficients a T P b l (pw a.p u)
  let A := powers a.Q (side a) R E
  let K := TerminalJetChain.tensor W B A
  have nil : Uses (theory M x) [] := by simp [Uses]
  have h : integralTerms (columnSumBody K) a.p (pairT (size a) (var 0)) L ∈ theory M x := by
    unfold integralTerms
    rw [all_iff g]
    simp only [Fm.subst_imp,subst_lt,subst_integral,subst_inst2,Syn.subst_inst_shift,
      Syn.subst_var,Syn.inst_zero]
    intro j hj
    have ctx := prepend hp (prepend nz (prepend (paid j hj) nil))
    exact close (maximal M x) ctx (integral_congr a.p
      ((column_sum_at K j (size a) (var 0)).eqTrans
        (TerminalJetChain.column_value W B A j (size a) (var 0)))
      (charged_moment a T P b l u R _ j E (item ctx 0) (item ctx 1) (item ctx 2)))
  have eq := weighted_sum g W Y B A (size a) L (var 0) eval
  have ctx := prepend hp (prepend h (prepend eq nil))
  exact close (maximal M x) ctx (integral_congr a.p (item ctx 2)
    (integral_sum (columnSumBody K) a.p (pairT (size a) (var 0)) L (item ctx 0) (item ctx 1)))

#print axioms weighted_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
