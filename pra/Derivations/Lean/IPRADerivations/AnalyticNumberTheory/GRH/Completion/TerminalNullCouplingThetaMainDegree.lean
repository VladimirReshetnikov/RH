import IPRADerivations.Algebra.FiniteSeries.WordDegreeBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaMainShift

/-! Allocate the clearing power according to the degree of a coefficient.

For an exponent starting in degree two, a term of order m vanishes
in every block below 2m. In the later blocks the degree already pays
for the denominator, so the unused power can be taken outside. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_main_below (p k F R S X d N A a m i : PTm n)
    (hA : Γ ⊢[PRAAx] jetVanish (pw p k) F N A a)
    (hi : Γ ⊢[PRAAx] lt i N) (low : Γ ⊢[PRAAx] lt i (a*m)) :
    Γ ⊢[PRAAx] entry (jetMainTerm p k F R S X d N A m) i ≐ coeffZero (pw p k) F := by
  refine jet_vanish_at _ _ _ _ _ _ ?_ hi low
  exact jet_vanish_scale _ _ _ _ _ _ (jet_vanish_act _ _ _ _ _ _ _ _ (jet_vanish_power _ _ _ _ _ _ _ _ hA))

theorem jet_main_degree (p k F R S X d L A m i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) A (FiniteSeries.wordBlock d L * two))
    (hi : Γ ⊢[PRAAx] lt i (wordLength d L)) :
    let q := pw p k
    let N := wordLength d L
    let j := quo i (FiniteSeries.wordBlock d L)
    Γ ⊢[PRAAx] entry (jetMainTerm p k F R S X d N A m) i ≐
      coeffScale q F (pw p (monus d j)) (entry (jetMainTerm p k F R S X j N A m) i) := by
  intro q N j
  ipra_cases (lt_or_le j (m+m)) as [low,paid] with [hp,hA,hi]
  · have small : _ ⊢[PRAAx] lt i (FiniteSeries.wordBlock d L * two * m) :=
      lt_congr (.eqRefl _) (by ipra_ring) (word_index_low d L (m+m) i low)
    refine (jet_main_below _ _ _ _ _ _ _ _ _ _ _ _ hA hi small).eqTrans ?_
    exact ((scalar_right_congr _ _ _ (jet_main_below _ _ _ _ _ _ _ _ _ _ _ _ hA hi small)).eqTrans
      (Coefficients.scalar_zero_vec _ _ _)).eqSymm
  · have hq := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
    have shift := jet_main_shift p k F R S X d N A j m hp hq (word_degree_le d L i hi) paid
    exact (entry_congr shift (.eqRefl _)).eqTrans (jet_scale_at _ _ _ _ _ _ hi)

#print axioms jet_main_below
#print axioms jet_main_degree

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
