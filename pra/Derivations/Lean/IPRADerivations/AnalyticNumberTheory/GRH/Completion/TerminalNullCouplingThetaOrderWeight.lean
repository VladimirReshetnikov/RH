import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaMainDegree
import IPRADerivations.Algebra.FiniteSeries.OffsetDilation

/-! Read a homogeneous term after clearing twice its order.

If block j contributes to order m then j is at least 2m. Give
the term the remaining factor p^(j−2m) at that address. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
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

theorem order_weight_at (p k F R S X d L A m i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) A (FiniteSeries.wordBlock d L * two))
    (hi : Γ ⊢[PRAAx] lt i (wordLength d L)) :
    let q := pw p k
    let N := wordLength d L
    let j := quo i (FiniteSeries.wordBlock d L)
    let T := jetMainTerm p k F R S X (m+m) N A m
    Γ ⊢[PRAAx] entry (jetMainTerm p k F R S X j N A m) i ≐
      entry (offsetDilation q F d L p (two*m) T) i := by
  intro q N j T
  refine Prf.eqTrans ?_ (offset_dilation_at _ _ _ _ _ _ _ _ hi).eqSymm
  have deg : Γ ⊢[PRAAx] two*m ≐ m+m := by ipra_ring
  ipra_rw [deg] using [subst_coeffScale,pw]
  ipra_cases (lt_or_le j (m+m)) as [low,paid] with [hp,hA,hi]
  · have small : _ ⊢[PRAAx] lt i (FiniteSeries.wordBlock d L * two * m) :=
      lt_congr (.eqRefl _) (by ipra_ring) (word_index_low d L (m+m) i low)
    refine (jet_main_below _ _ _ _ _ _ _ _ _ _ _ _ hA hi small).eqTrans ?_
    exact ((scalar_right_congr _ _ _ (jet_main_below _ _ _ _ _ _ _ _ _ _ _ _ hA hi small)).eqTrans
      (scalar_zero_vec _ _ _)).eqSymm
  · have hq := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
    have shift := jet_main_shift p k F R S X j N A (m+m) m hp hq paid (le_refl _)
    exact (entry_congr shift (.eqRefl _)).eqTrans (jet_scale_at _ _ _ _ _ _ hi)

#print axioms order_weight_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
