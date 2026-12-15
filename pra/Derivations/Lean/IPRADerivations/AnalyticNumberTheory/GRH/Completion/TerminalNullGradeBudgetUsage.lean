import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetPair

/-! The merged exponent vector of a pair records the exact expense.
No distinctness condition on the two slots is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open TerminalFillingKronecker (mergeCounts subst_mergeCounts merged_counts_at zeroCounts subst_zeroCounts
  weighted_counts_merge weighted_counts_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export LeanProofs.IPRA.Foundations.WeightedCounts (charge_merge charge_empty point_entry charge_point)

def usage (N z : PTm n) :=
  mergeCounts (pointPowers N (fstT (sndT z)) (fstT z))
    (pointPowers N (sndT (sndT z)) one) N
ipra_subst usage

theorem charge_usage (C N z : PTm n) (h : Γ ⊢[PRAAx] valid N z) :
    Γ ⊢[PRAAx] TerminalJetChain.charge C (usage N z) N ≐ expense C z :=
  (charge_merge C _ _ _).eqTrans (congrAdd
    (charge_point _ _ _ _ h.andE₁) ((charge_point _ _ _ _ h.andE₂).eqTrans (one_mul _)))

#print axioms charge_usage

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget
