import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorBudgetOrders

/-! The computed order table needs no independent accuracy
hypothesis. Integrality and the local frame inequality suffice. -/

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
open RationalDeterminantPrimeIntegral (integral)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def localMatrices (G D I : PTm 1) (Ω : Set (Fm PTm 1)) : Prop :=
  ∀ s : PTm 1, lt s a.Q ∈ Ω → ∀ h : PTm 1, lt h a.N ∈ Ω →
    realNonzero (determinant G s h) ∈ Ω ∧ integral a.p (fstT (determinant G s h)) ∈ Ω ∧
      le (pw a.p a.J * D * exponent a.p G s h) (I * frame a s h) ∈ Ω

theorem computed_rates (G D I : PTm 1) (h : localMatrices a G D I (theory M x)) :
    rates a D I (orderTable a.p G a.Q a.N) (theory M x) := by
  intro s hs k hk
  have ctx := prepend hs (prepend hk (prepend (h s hs k hk).2.2 (by simp [Uses] : Uses (theory M x) [])))
  have e := order_at a.p G a.Q a.N s k (item ctx 0) (item ctx 1)
  exact close (maximal M x) ctx (le_congr (congrMul (.eqRefl _) e.eqSymm) (.eqRefl _) (item ctx 2))

theorem computed_orders (E V G C m b D I : PTm 1)
    (hp : prime a.p ∈ theory M x) (hb : le b a.N ∈ theory M x)
    (shape : setup (records a.records E V G C m a.Q b) a.records a.Q ∈ theory M x)
    (h : localMatrices a G D I (theory M x)) :
    orders a V G (orderTable a.p G a.Q a.N) (theory M x) := by
  intro s hs j hj
  let k := sndT (entry (entry V s) j)
  have nil : Uses (theory M x) [] := by simp [Uses]
  have use := prepend shape (prepend hs (prepend hj (prepend hb nil)))
  have slots := records_layout a.records E V G C m a.Q b s (item use 0) (item use 1)
  have hk : lt k a.N ∈ theory M x := close (maximal M x) use
    (lt_of_lt_of_le (MinorSource.safe_at _ _ _ _ _ j zero slots (item use 2)).andE₂.andE₁ (item use 3))
  obtain ⟨nz,hi,_⟩ := h s hs k hk
  have ctx := prepend hp (prepend hs (prepend hk (prepend nz (prepend hi nil))))
  exact close (maximal M x) ctx (priced_congr (.eqRefl _) (order_at a.p G a.Q a.N s k
    (item ctx 1) (item ctx 2)) (order_of_integral a.p G s k (item ctx 0) (item ctx 3) (item ctx 4)))

#print axioms computed_rates
#print axioms computed_orders

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget
