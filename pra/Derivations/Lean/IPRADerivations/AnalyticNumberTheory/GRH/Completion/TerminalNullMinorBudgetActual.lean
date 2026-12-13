import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorBudgetBases

/-! The actual charged matrices satisfy the block guards and the
raw coefficient coverage test with precisely the unused slack. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem covered_frames (g : Generated M x) (E V A B m b D I W w : PTm 1)
    (hp : prime a.p ∈ theory M x) (hb : le b a.N ∈ theory M x)
    (shape : setup (records a.records E V (matrices a D I A) (powers a.p W a.Q b) m a.Q b)
      a.records a.Q ∈ theory M x)
    (base : bases a A B (theory M x))
    (charge : le (fillingCharge a W V) w ∈ theory M x) (num : fitsCounts a V (theory M x))
    (K d l s q r e y X : PTm 1)
    (scale : TerminalJetExponential.scales a.p D I K ∈ theory M x)
    (degree : (d ≐ D*s+r) ∈ theory M x)
    (order : (D*q+r ≐ (a.p+one)*l + e) ∈ theory M x)
    (raw : remaining (pw a.p a.J) D I l e a.cost w (fee a (fees a D I) W V) y ∈ theory M x)
    (price : (nonzero X ⟶ zle (ZT.ofNat y) (ν a.p X)) ∈ theory M x) :
    let G := matrices a D I A
    let C := powers a.p W a.Q b
    let T := records a.records E V G C m a.Q b
    Blend.blocks a V G C (theory M x) ∧
      Blend.covers a.p (a.shift D I d w)
        (RationalArithmetic.multiply (RawOrder.multiplier a.p l s q) X) (Blend.mass a T) ∈ theory M x := by
  intro G C T
  have ord := frame_orders a E V A B C m b D I hp hb shape base
  have h := power_costs a E V G m b (fees a D I) W hp shape ord
  exact ⟨blocks_of_costs a V G C (fees a D I) W h,
    covered_records a g E V G C m b D I (fees a D I) W w hp hb shape h charge
      (frame_rates a D I hp scale.1) num K d l s q r e y X scale degree order raw price⟩

#print axioms covered_frames

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget
