import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetPrices

/-! Specialize the generic grade table to the full network at
scale p^J D. The histogram keeps the exact observed multiplicities. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open MinorBudget (rows detBody chargeBody counts subst_counts)
open MinorSource (records degree)
open MinorAxis (setup)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (a : FamilyNetwork n)

def labels (b W D I : PTm n) := grades a.Q b (rows a) W I (pw a.p a.J * D)

def amount (b W D I d e : PTm n) :=
  TerminalJetChain.charge (labels a b W D I)
    (TerminalFillingTraceLabelCounts.degreeCounts (succ d) e (slotCount a.Q b)) (slotCount a.Q b)

def histogram (V : PTm n) := counts a.records V a.Q a.N

def observed (V : PTm n) := weighted (sums (rows a) a.Q a.N) (histogram a V) a.Q a.N

def filling (W V : PTm n) := MinorBudget.total chargeBody a.records W V a.Q

theorem network_cost :
    Γ ⊢[PRAAx] weighted (sums (rows a) a.Q a.N) a.counts a.Q a.N ≐ a.cost :=
  frame_cost a.p a.degree a.S a.m a.J a.directions a.marks a.counts a.forward a.inverse a.edges
    a.N a.r a.Q

theorem observed_le (V : PTm n)
    (num : Γ ⊢[PRAAx] enough (histogram a V) a.counts a.Q a.N) :
    Γ ⊢[PRAAx] le (observed a V) a.cost :=
  le_congr (.eqRefl _) (network_cost a) (compare_counts _ _ _ _ _ num)

theorem observed_eq (V : PTm n)
    (num : Γ ⊢[PRAAx] a.counts ≐ histogram a V) :
    Γ ⊢[PRAAx] observed a V ≐ a.cost := by
  refine Prf.eqTrans ?_ (network_cost a)
  unfold observed
  ipra_rw [num] using [subst_weighted]

#print axioms network_cost
#print axioms observed_le
#print axioms observed_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget
