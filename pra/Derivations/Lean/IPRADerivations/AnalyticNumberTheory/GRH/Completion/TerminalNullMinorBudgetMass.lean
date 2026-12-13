import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorBudgetColumn

/-! The exact valuation of the real determinant mass in the original
network is the sum of the column determinant orders and the filling charge. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open RationalPrimeValuation (nonzero subst_nonzero subst_value)
open Blend (realNonzero subst_realNonzero)
local notation "ν" => RationalPrimeValuation.value
open MinorSource (records)
open MinorSite (count)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def costs (V G C t W : PTm 1) (Ω : Set (Fm PTm 1)) : Prop :=
  ∀ s : PTm 1, lt s a.Q ∈ Ω → ∀ j : PTm 1, lt j (count a.records s) ∈ Ω →
    columnData a.p G C t W s (entry (entry V s) j) Ω

def detCost (t V : PTm 1) := total detBody a.records t V a.Q
def fillingCharge (W V : PTm 1) := total chargeBody a.records W V a.Q

theorem mass_price (g : Generated M x) (E V G C m b t W : PTm 1)
    (hp : prime a.p ∈ theory M x) (h : costs a V G C t W (theory M x)) :
    let T := records a.records E V G C m a.Q b
    (nonzero (Blend.mass a T) ⋏ ZT.eq (ν a.p (Blend.mass a T))
      (ZT.ofNat (detCost a t V + fillingCharge a W V))) ∈ theory M x := by
  intro T
  have all : priced a.p (MinorAxis.factors T a.records a.Q)
      (detCost a t V + fillingCharge a W V) ∈ theory M x := by
    unfold MinorAxis.factors detCost fillingCharge total
    refine split_in_model g MinorAxis.factorBody (siteBody detBody) (siteBody chargeBody) a.p a.Q
      (MinorAxis.data T a.records zero) (pairT a.records (pairT t V)) (pairT a.records (pairT W V)) hp ?_
    intro s hs
    have v := site_price g a.p G C t W s (entry V s) (count a.records s) hp (h s hs)
    have ctx := prepend hs (prepend v (by simp [Uses] : Uses (theory M x) []))
    exact close (maximal M x) ctx (priced_congr ((MinorAxis.factor_at T a.records zero s).eqTrans
      (Blend.record_factor a.records E V G C m a.Q b s (item ctx 0)))
      (congrAdd (site_at detBody a.records t V s) (site_at chargeBody a.records W V s)) (item ctx 1))
  have ctx := prepend all (by simp [Uses] : Uses (theory M x) [])
  exact close (maximal M x) ctx (.andI (item ctx 0).andE₁.andE₂ (item ctx 0).andE₂)

#print axioms mass_price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget
