import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerDigitsDecrease
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetUsage

/-! Removing one occurrence lowers the weighted exponent by the charge of that direction. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalFillingKronecker (totalDegree)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (subst_mergeCounts merged_counts_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem charge_decrease (C A B N v : PTm n)
    (hv : Γ ⊢[PRAAx] lt v N) (h : Γ ⊢[PRAAx] decreaseAt A B N v) :
    Γ ⊢[PRAAx] TerminalJetChain.charge C B N + entry C v ≐ TerminalJetChain.charge C A N := by
  have point := (GradeBudget.charge_point C N v one hv).eqTrans (one_mul _)
  refine (congrAdd (.eqRefl _) point.eqSymm).eqTrans
    ((GradeBudget.charge_merge C B (pointPowers N v one) N).eqSymm.eqTrans ?_)
  apply sum_congr_bounded
  ipra_enter [ht] with [h] using [subst_pairT,subst_pointPowers,subst_mergeCounts,subst_decreaseAt]
  refine (TerminalJetChain.charge_at _ _ _).eqTrans
    (Prf.eqTrans ?_ (TerminalJetChain.charge_at _ _ _).eqSymm)
  refine congrMul (.eqRefl _) ((merged_counts_at _ _ _ _ ht).eqTrans ?_)
  exact (congrAdd (.eqRefl _) ((point_powers_at _ _ _ _ ht).eqTrans (Common.mul_one_right _))).eqTrans
    (decrease_at _ _ _ _ _ h ht)

theorem lower_charge (C b j N v : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hj : Γ ⊢[PRAAx] lt j (pw b N)) (hv : Γ ⊢[PRAAx] lt v N)
    (pos : Γ ⊢[PRAAx] le one (entry (degreeCounts b j N) v)) :
    Γ ⊢[PRAAx] TerminalJetChain.charge C (degreeCounts b (monus j (pw b v)) N) N + entry C v ≐
      TerminalJetChain.charge C (degreeCounts b j N) N :=
  charge_decrease _ _ _ _ _ hv (lower_decrease _ _ _ _ hb hj hv pos)

#print axioms charge_decrease
#print axioms lower_charge

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
