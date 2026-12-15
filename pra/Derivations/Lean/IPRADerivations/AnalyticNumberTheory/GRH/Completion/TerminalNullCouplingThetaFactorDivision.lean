import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedProduct
import IPRADerivations.Algebra.FiniteSeries.Redilation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedInverse

/-! # Construct a prefactor by testing the corrected coefficients

Multiply the proposed source Y by the inverse exponential. If every
coordinate of the result in degree j is divisible by p^j, its quotients
supply the prefactor required by the factor identity. -/

set_option autoImplicit false
set_option maxHeartbeats 2250000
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

def removeExponential (p k F R S X d L Y A : PTm n) :=
  let q := pw p k
  let N := wordLength d L
  jetMul q F R S N Y (clearedExp p k F R S X d L (jetScale q F N (pred q) A) (quo d two))
ipra_subst removeExponential [subst_jetMul,subst_clearedExp,subst_jetScale,subst_wordLength,pw,quo]

theorem exponential_removed (p k F R S X d L Y A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A)
    (low : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) A (FiniteSeries.wordBlock d L * two))
    (unit : Γ ⊢[PRAAx] jetMul (pw p k) F R S (wordLength d L) Y
      (jetUnit (pw p k) F R S (wordLength d L)) ≐ Y) :
    Γ ⊢[PRAAx] jetMul (pw p k) F R S (wordLength d L) (removeExponential p k F R S X d L Y A)
      (clearedExp p k F R S X d L A (quo d two)) ≐ Y :=
  (jet_mul_assoc _ _ _ _ _ _ _ _ hq hF hR).eqTrans
    ((jet_mul_congr _ _ _ _ _ (.eqRefl _) (cleared_exp_inverse _ _ _ _ _ _ _ _ _ hp hq hF hR supp low)).eqTrans unit)

theorem factor_of_divisibility (p k F R S X d L Y A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A)
    (low : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) A (FiniteSeries.wordBlock d L * two))
    (supportY : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) Y)
    (unit : Γ ⊢[PRAAx] jetMul (pw p k) F R S (wordLength d L) Y
      (jetUnit (pw p k) F R S (wordLength d L)) ≐ Y)
    (div : Γ ⊢[PRAAx] degreeDivisible p F d L (removeExponential p k F R S X d L Y A)) :
    let W := quotientWords p F d L (removeExponential p k F R S X d L Y A)
    Γ ⊢[PRAAx] Y ≐ clearedProduct p k F R S X d L W A (quo d two) := by
  intro W
  have pos := le_trans Common.one_le_two hq
  have fix := (jet_scale_congr _ _ _ (.eqRefl one) unit.eqSymm).eqTrans
    ((jet_mul_scaled _ _ _ _ _ _ _ _ pos hF).eqTrans
      ((jet_mul_congr _ _ _ _ _ (.eqRefl _) (jet_unit_one _ _ _ _ _ hq hF hR)).eqTrans unit))
  refine (exponential_removed p k F R S X d L Y A hp hq hF hR supp low unit).eqSymm.eqTrans ?_
  refine jet_mul_congr _ _ _ _ _ (Prf.eqSymm ?_) (.eqRefl _)
  refine redilation _ _ _ _ _ _ _ (le_trans Common.one_le_two hp.andE₁) ?_ ?_ div
  · exact jet_support_mul _ _ _ _ _ _ _ _ _ (word_support_closed _ _) supportY
      (cleared_exp_support _ _ _ _ _ _ _ _ _ _ (jet_support_scale _ _ _ _ _ _ _ supp))
  · exact (jet_scale_mul _ _ _ _ _ _ _ _ pos).eqSymm.eqTrans
      (jet_mul_congr _ _ _ _ _ fix (.eqRefl _))

#print axioms exponential_removed
#print axioms factor_of_divisibility

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
