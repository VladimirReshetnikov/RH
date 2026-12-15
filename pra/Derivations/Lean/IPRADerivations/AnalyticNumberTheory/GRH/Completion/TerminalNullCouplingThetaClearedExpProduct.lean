import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFrobenius
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedOrder
import IPRADerivations.Algebra.FiniteSeries.WordOrder
import IPRADerivations.Algebra.FiniteSeries.SupportPower
import IPRADerivations.Algebra.FiniteSeries.VanishingSums

/-! Multiply two exponentials cleared separately by total degree.

Both factors use the original precision throughout. The fixed cutoff
is sufficient because both arguments vanish below degree two. -/

set_option autoImplicit false
set_option maxHeartbeats 2050000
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

theorem cleared_exp_product (p k F R S X d L A B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (suppA : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A)
    (suppB : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) B)
    (hA : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) A (FiniteSeries.wordBlock d L * two))
    (hB : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) B (FiniteSeries.wordBlock d L * two)) :
    let q := pw p k
    let N := wordLength d L
    let exp := fun Z => clearedExp p k F R S X d L Z (quo d two)
    Γ ⊢[PRAAx] exp (jetAdd q F N A B) ≐ jetMul q F R S N (exp A) (exp B) := by
  intro q N exp
  have a := cleared_order p k F R S X d L A (quo d two) hp hq hF hR suppA hA
  have b := cleared_order p k F R S X d L B (quo d two) hp hq hF hR suppB hB
  have ab := cleared_order p k F R S X d L (jetAdd q F N A B) (quo d two) hp hq hF hR
    (jet_support_add _ _ _ _ _ _ _ suppA suppB) (jet_vanish_add _ _ _ _ _ _ hA hB)
  refine ab.eqTrans (Prf.eqTrans ?_ (jet_mul_congr _ _ _ _ _ a b).eqSymm)
  have add := offset_dilation_add q F d L p two A B (le_trans Common.one_le_two hq)
  ipra_rw [add] using [subst_orderExp]
  exact order_exp_product p k F R S X N _ _ (FiniteSeries.wordBlock d L * two) (quo d two)
    hp hq hF hR (offset_dilation_vanish _ _ _ _ _ _ _ _ hA)
    (offset_dilation_vanish _ _ _ _ _ _ _ _ hB) (word_half_cutoff d L).andE₂

#print axioms cleared_exp_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
