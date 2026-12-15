import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorBudgetEntries
import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.ShiftReserve

/-! The scaled network cost and the total charge together cover
the actual source mass. No quotient is taken at this stage. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget

export LeanProofs.IPRA.Analysis.GradedExponential
  (reserve reserve_value use_reserve)

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open MinorSource (records)
open MinorSite (count)
open MinorAxis (setup)
open Primes (prime)
open RationalPrimeValuation (nonzero subst_nonzero subst_value)
open Blend (realNonzero subst_realNonzero)
local notation "ν" => RationalPrimeValuation.value

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def fee (t W V : PTm 1) := detCost a t V + fillingCharge a W V

theorem mass_bill (g : Generated M x) (E V G C m b D I t W w : PTm 1)
    (hp : prime a.p ∈ theory M x) (hb : le b a.N ∈ theory M x)
    (shape : setup (records a.records E V G C m a.Q b) a.records a.Q ∈ theory M x)
    (h : costs a V G C t W (theory M x)) (charge : le (fillingCharge a W V) w ∈ theory M x)
    (rate : rates a D I t (theory M x)) (num : fitsCounts a V (theory M x)) :
    let T := records a.records E V G C m a.Q b
    nonzero (Blend.mass a T) ∈ theory M x ∧
      zle (ν a.p (Blend.mass a T)) (ZT.ofNat (fee a t W V)) ∈ theory M x ∧
      le (pw a.p a.J * D * fee a t W V) (I * a.cost + pw a.p a.J * D * w) ∈ theory M x := by
  intro T
  have value := mass_price a g E V G C m b t W hp h
  have cost := determinant_bound a g E V G C m b D I t hb shape rate num
  have ctx := prepend value (prepend cost (prepend charge (by simp [Uses] : Uses (theory M x) [])))
  exact ⟨value.1,close (maximal M x) ctx
    (le_congr (.eqRefl _) (item ctx 0).andE₂ (le_refl _)),
    close (maximal M x) ctx (GradedExponential.combined_bound _ _ _ _ _ _ _ (item ctx 1) (item ctx 2))⟩

#print axioms mass_bill

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget
