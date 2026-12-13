import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorBudgetLocal

/-! Integral inverse pairs on the input bases discharge both the
orders and the rates on all actual record determinants. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open Primes (prime)
open RationalPrimeValuation (nonzero subst_nonzero subst_value)
open Blend (realNonzero subst_realNonzero)
local notation "ν" => RationalPrimeValuation.value
open RationalDeterminantPrimeIntegral (integralMatrix inverseAgreement)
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

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def bases (A B : PTm 1) (Ω : Set (Fm PTm 1)) : Prop :=
  ∀ s : PTm 1, lt s a.Q ∈ Ω → ∀ h : PTm 1, lt h a.N ∈ Ω →
    integralMatrix a.p (cell A s h) h ∈ Ω ∧ integralMatrix a.p (cell B s h) h ∈ Ω ∧
      inverseAgreement (cell A s h) (cell B s h) h ∈ Ω

theorem frame_rates (D I : PTm 1) (hp : prime a.p ∈ theory M x) (hd : le one D ∈ theory M x) :
    rates a D I (fees a D I) (theory M x) := by
  intro s hs h hh
  have ctx := prepend hp (prepend hd (prepend hs (prepend hh (by simp [Uses] : Uses (theory M x) []))))
  exact close (maximal M x) ctx (matrix_rate a D I s h (item ctx 0) (item ctx 1) (item ctx 2) (item ctx 3))

theorem frame_orders (E V A B C m b D I : PTm 1)
    (hp : prime a.p ∈ theory M x) (hb : le b a.N ∈ theory M x)
    (shape : setup (records a.records E V (matrices a D I A) C m a.Q b) a.records a.Q ∈ theory M x)
    (h : bases a A B (theory M x)) :
    orders a V (matrices a D I A) (fees a D I) (theory M x) := by
  intro s hs j hj
  let k := sndT (entry (entry V s) j)
  have nil : Uses (theory M x) [] := by simp [Uses]
  have use := prepend shape (prepend hs (prepend hj (prepend hb nil)))
  have slots := records_layout a.records E V (matrices a D I A) C m a.Q b s (item use 0) (item use 1)
  have hk : lt k a.N ∈ theory M x := close (maximal M x) use
    (lt_of_lt_of_le (MinorSource.safe_at _ _ _ _ _ j zero slots (item use 2)).andE₂.andE₁ (item use 3))
  obtain ⟨ha,hi,inv⟩ := h s hs k hk
  have ctx := prepend hp (prepend hs (prepend hk (prepend ha (prepend hi (prepend inv nil)))))
  exact close (maximal M x) ctx (matrix_price a D I A B s k (item ctx 0) (item ctx 1) (item ctx 2)
    (item ctx 3) (item ctx 4) (item ctx 5))

#print axioms frame_rates
#print axioms frame_orders

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget
