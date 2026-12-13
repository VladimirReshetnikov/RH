import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorBudgetNetwork

/-! The generated powers supply both the nonzero guards and the
claimed orders. The remaining local tests are on determinants only. -/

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
open GaussianScalarDeterminant (scalarDet)
open GaussianPolynomialDeterminantTerms (cell)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def orders (V G t : PTm 1) (Ω : Set (Fm PTm 1)) : Prop :=
  ∀ s : PTm 1, lt s a.Q ∈ Ω → ∀ j : PTm 1, lt j (count a.records s) ∈ Ω →
    let h := sndT (entry (entry V s) j)
    priced a.p (scalarDet (cell G s h) h) (cell t s h) ∈ Ω

theorem power_costs (E V G m b t W : PTm 1)
    (hp : prime a.p ∈ theory M x)
    (shape : setup (records a.records E V G (powers a.p W a.Q b) m a.Q b) a.records a.Q ∈ theory M x)
    (h : orders a V G t (theory M x)) :
    costs a V G (powers a.p W a.Q b) t W (theory M x) := by
  intro s hs j hj
  refine ⟨h s hs j hj,?_⟩
  intro i hi
  have ctx := prepend shape (prepend hp (prepend hs (prepend hj (prepend hi
    (by simp [Uses] : Uses (theory M x) [])))))
  apply close (maximal M x) ctx
  have layout := records_layout a.records E V G (powers a.p W a.Q b) m a.Q b s
    (item ctx 0) (item ctx 2)
  have range := (MinorSource.safe_at _ _ _ _ _ j i layout (item ctx 3)).andE₂
  exact priced_congr (power_at a.p W a.Q b s _ _ (item ctx 2) range.andE₁
    (range.andE₂.impE (item ctx 4))) (.eqRefl _) (priced_power _ _ (item ctx 1))

theorem blocks_of_costs (V G C t W : PTm 1) (h : costs a V G C t W (theory M x)) :
    Blend.blocks a V G C (theory M x) := by
  intro s hs j hj
  have d := h s hs j hj
  exact ⟨d.1.1,fun i hi => (d.2 i hi).1⟩

#print axioms power_costs
#print axioms blocks_of_costs

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget
