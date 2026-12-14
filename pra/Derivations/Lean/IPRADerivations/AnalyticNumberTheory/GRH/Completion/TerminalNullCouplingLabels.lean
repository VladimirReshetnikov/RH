import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingDenseEval
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingGrid

/-! Evaluate the dense coefficient table by summing the original contributions modulo the full lift precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open Fermat (subst_prime)
open MinorSubst (address subst_address volume subst_volume)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem paired_eval_labels (p F S H M d N b m s t r k z l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hl : Γ ⊢[PRAAx] lt l F) :
    let q := pw p (succ H)
    Γ ⊢[PRAAx] entry (eval q F (pairedSeries p F S H M d N b m s t r k) z) l ≐
      rem (ap2 (sumF (oB labelGrid)) (pw (succ d) N) (pairT m (productData p F S H M d N b m s t r k z l))) q := by
  intro q
  have hq := Common.pos_pw (Common.pos_of_two_le hp.andE₁) (succ H)
  refine (paired_eval_at p F S H M d N b m s t r k z l hl).eqTrans (rem_sum_congr _ _ _ _ _ hq ?_)
  ipra_enter [_hj] with [hq] using [subst_pairedEvalData,subst_productData,pw]
  refine (congrAp2 remF (paired_eval_term _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
  refine Prf.eqTrans ?_ (congrAp2 remF (label_by_index _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqSymm (.eqRefl _))
  exact rem_mul_congr hq (.eqRefl _) (Division.rem_idempotent hq)

#print axioms paired_eval_labels

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
