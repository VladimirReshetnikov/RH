import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedExpProduct
import IPRADerivations.Algebra.FiniteSeries.Interchange
import IPRADerivations.Algebra.FiniteSeries.WordProduct

/-! Factor a degree-cleared source with two integral prefactors.

The exponent arguments add and the prefactors multiply by ordinary
truncated convolution. No division by a power of the prime occurs. -/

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

theorem cleared_factors (p k F R S X d L W V A B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (suppA : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A)
    (suppB : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) B)
    (hA : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) A (FiniteSeries.wordBlock d L * two))
    (hB : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) B (FiniteSeries.wordBlock d L * two)) :
    let q := pw p k
    let N := wordLength d L
    let factor := fun T Z => clearedProduct p k F R S X d L T Z (quo d two)
    Γ ⊢[PRAAx] factor (FiniteSeries.wordProduct d L q F R S W V) (jetAdd q F N A B) ≐
      jetMul q F R S N (factor W A) (factor V B) := by
  intro q N factor
  have pref := word_dilation_product d L q F R S p W V (le_trans Common.one_le_two hq) hF
  have exps := cleared_exp_product p k F R S X d L A B hp hq hF hR suppA suppB hA hB
  exact (jet_mul_congr q F R S N pref exps).eqTrans
    (jet_mul_interchange _ _ _ _ _ _ _ _ _ hq hF hR)

#print axioms cleared_factors

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
