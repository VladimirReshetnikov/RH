import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaOrderWeight
import IPRADerivations.Algebra.FiniteSeries.OffsetPower
import IPRADerivations.Algebra.FiniteSeries.DegreeActions
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetTotal
import IPRADerivations.Algebra.FiniteSeries.ExponentialProduct

/-! Put the remaining powers of p into the exponential argument.

For each occurrence of a degree-j term in the argument, allocate
p^(j−2) to the argument and p² to the order weight. The low-order
hypothesis makes the truncated subtraction exact on every contributing
term. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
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

theorem order_argument (p k F R S X d L A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A)
    (hA : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) A (FiniteSeries.wordBlock d L * two)) :
    let q := pw p k
    let N := wordLength d L
    let T := fun Z => jetMainTerm p k F R S X (m+m) N Z m
    Γ ⊢[PRAAx] offsetDilation q F d L p (two*m) (T A) ≐
      T (offsetDilation q F d L p two A) := by
  have pos := le_trans Common.one_le_two hq
  refine (degree_weights_scale _ _ _ _ _ _ _ _ pos).eqTrans ?_
  refine jet_scale_congr _ _ _ (.eqRefl _) ?_
  refine (degree_weights_act _ _ _ _ _ _ _ _ _ _ pos hF).eqTrans ?_
  exact jet_act_congr _ _ _ _ _ (.eqRefl _)
    (offset_dilation_power _ _ _ _ _ _ _ _ _ _ hq hF hR supp hA)

theorem order_argument_at (p k F R S X d L A m i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A)
    (hA : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) A (FiniteSeries.wordBlock d L * two))
    (hi : Γ ⊢[PRAAx] lt i (wordLength d L)) :
    let q := pw p k
    let N := wordLength d L
    let j := quo i (FiniteSeries.wordBlock d L)
    let B := offsetDilation q F d L p two A
    Γ ⊢[PRAAx] entry (jetMainTerm p k F R S X j N A m) i ≐
      entry (jetMainTerm p k F R S X (m+m) N B m) i :=
  (order_weight_at _ _ _ _ _ _ _ _ _ _ _ hp hA hi).eqTrans
    (entry_congr (order_argument _ _ _ _ _ _ _ _ _ _ hq hF hR supp hA) (.eqRefl _))

#print axioms order_argument
#print axioms order_argument_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
