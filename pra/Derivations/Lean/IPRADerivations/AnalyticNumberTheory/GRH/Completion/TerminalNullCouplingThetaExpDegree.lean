import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaMainDegree
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetSupport
import IPRADerivations.Algebra.FiniteSeries.ScaledEntrySum
import IPRADerivations.Foundations.SequenceEntries

/-! Read the exponential with its own clearing degree at each address.

The exponential order cutoff m stays fixed. Terms beyond half the
degree of the address make no contribution, so the residue of an
unpaid ratio is never used to recover a nonzero coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem exponential_degree (p k F R S X d L A m i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) A (FiniteSeries.wordBlock d L * two))
    (hi : Γ ⊢[PRAAx] lt i (wordLength d L)) :
    let q := pw p k
    let N := wordLength d L
    let j := quo i (FiniteSeries.wordBlock d L)
    Γ ⊢[PRAAx] entry (jetExponential p k F R S X d N A m) i ≐
      coeffScale q F (pw p (monus d j)) (entry (jetExponential p k F R S X j N A m) i) := by
  intro q N j
  have hq := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  unfold jetExponential
  refine scaled_entry_sum jetMainBody jetMainBody _ _ _ _ _ _ _ _ hq hi ?_
  unfold j N
  ipra_enter [_hr] with [hp,hA,hi] using [subst_jetMainData,subst_jetVanish,subst_wordLength,
    FiniteSeries.subst_wordBlock,subst_prime,pw,quo]
  refine (entry_congr (jet_main_at _ _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
  refine Prf.eqTrans ?_ (scalar_right_congr _ _ _
    (entry_congr (jet_main_at _ _ _ _ _ _ _ _ _ _) (.eqRefl _))).eqSymm
  exact jet_main_degree _ _ _ _ _ _ _ _ _ _ _ hp hA hi

#print axioms exponential_degree

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
