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
open TerminalJetChain (charge_weights labelWeight)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem charge_merge (C A B N : PTm n) :
    Γ ⊢[PRAAx] TerminalJetChain.charge C (mergeCounts A B N) N ≐ TerminalJetChain.charge C A N + TerminalJetChain.charge C B N :=
  (charge_weights _ _ _).eqTrans ((weighted_counts_merge labelWeight _ _ _ _).eqTrans
    (congrAdd (charge_weights _ _ _).eqSymm (charge_weights _ _ _).eqSymm))

theorem charge_empty (C N : PTm n) : Γ ⊢[PRAAx] TerminalJetChain.charge C (zeroCounts N) N ≐ zero :=
  (charge_weights _ _ _).eqTrans (weighted_counts_zero labelWeight _ _)

theorem point_entry (C x q i : PTm n) :
    Γ ⊢[PRAAx] entry C i * (eqb x i * q) ≐ eqb x i * (q * entry C x) := by
  ipra_cases (eq_or_ne x i) as [h,ne]
  · ipra_rw [h] using [subst_entry]
    ipra_ring
  · ipra_rw [eqb_of_ne ne]
    ipra_ring

theorem charge_point (C N x q : PTm n) (hx : Γ ⊢[PRAAx] lt x N) :
    Γ ⊢[PRAAx] TerminalJetChain.charge C (pointPowers N x q) N ≐ q * entry C x := by
  apply sum_point _ _ _ _ _ hx
  ipra_enter [hi] using [subst_pairT,subst_pointPowers,subst_entry]
  refine (TerminalJetChain.charge_at _ _ _).eqTrans ((congrMul (.eqRefl _) (point_powers_at _ _ _ _ hi)).eqTrans ?_)
  exact point_entry _ _ _ _

def usage (N z : PTm n) :=
  mergeCounts (pointPowers N (fstT (sndT z)) (fstT z))
    (pointPowers N (sndT (sndT z)) one) N
ipra_subst usage

theorem charge_usage (C N z : PTm n) (h : Γ ⊢[PRAAx] valid N z) :
    Γ ⊢[PRAAx] TerminalJetChain.charge C (usage N z) N ≐ expense C z :=
  (charge_merge C _ _ _).eqTrans (congrAdd
    (charge_point _ _ _ _ h.andE₁) ((charge_point _ _ _ _ h.andE₂).eqTrans (one_mul _)))

#print axioms charge_merge
#print axioms charge_empty
#print axioms point_entry
#print axioms charge_point
#print axioms charge_usage

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget
