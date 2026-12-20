import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTupleClearWeight

/-! The selected input is arbitrary among the valid tuples with nonzero
coefficient. The rational row can have unrelated denominators. The
comparison uses the single product over the row, and its conclusion
uses the valuation of the original coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (of_derivation)
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalModelGuard (theory)
open TerminalModelNumerals (Generated)
open TerminalRateAccount (prepend item)
open Primes (prime)
open TerminalJetExponential (scales)
open RationalPrimeValuation (nonzero)
open RationalSupMetric (rowDenominator)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)
    (g : Generated M x) (hp : prime a.p ∈ theory M x)
    (D I C : PTm 1) (hI : le I D ∈ theory M x) (hs : scales a.p D I C ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (lim : a.limited ∈ theory M x)

theorem replayedJet.change {H d cost W V z : PTm 1} (eq : (W ≐ V) ∈ theory M x)
    (h : a.replayedJet D I (theory M x) H d cost V z) :
    a.replayedJet D I (theory M x) H d cost W z := by
  obtain ⟨A,G,Q,N,b,L,m,y,hd,hc,small,hom,rows,matchAt⟩ := h
  have use := ipra_uses [eq, matchAt]
  exact ⟨A,G,Q,N,b,L,m,y,hd,hc,small,hom,rows,
    of_derivation use (change_multiplier _ _ _ _ _ _ (item use 0) (item use 1))⟩

include g hp hI hs perm lim
variable (b : PTm 1) (hb : le b a.N ∈ theory M x) (ok : a.valid (theory M x))
    (R i : PTm 1) (hi : lt i a.words ∈ theory M x)
    (fits : tupleFits a.Q a.base a.records i ∈ theory M x) (hq : nonzero (entry R i) ∈ theory M x)
include hb ok hi fits hq

theorem schur_cleared_estimate (d w : PTm 1) :
    let T := clearRow R a.words
    let u := a.shift D I d w
    let H := rowOrder a.p u T i
    let Z := a.schurSum H b (a.weights H u T)
    ∃ l : PTm 1, lt l a.degree ∈ theory M x ∧ (rem (entry Z l) (pw a.p (succ H)) ≐ zero) ∉ theory M x ∧
      (∀ cost : PTm 1, a.replayedJet D I (theory M x) H d cost (rowDenominator R a.words) (entry Z l) →
        clearedEstimate a.p a.J D I C d cost w a.fees (entry R i) ∈ theory M x) := by
  intro T u H Z
  have use := ipra_uses [hp, hi, hq]
  have den := of_derivation use (clear_denominator R a.words i (item use 1))
  have nz := of_derivation use (clear_value a.p R a.words i (item use 0) (item use 1) (item use 2)).andE₁
  obtain ⟨l,hl,live,bound⟩ := a.schur_replayed_estimate g hp D I C hI hs perm lim b hb ok T i hi fits nz d w
  refine ⟨l,hl,live,?_⟩
  intro cost jet
  have result := bound cost (replayedJet.change a D I den jet)
  have ctx := prepend result use
  exact of_derivation ctx (estimate_of_clear _ _ _ _ _ _ _ _ _ _ _ _
    (item ctx 1) (item ctx 2) (item ctx 3) (item ctx 0))

#print axioms replayedJet.change
#print axioms schur_cleared_estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
