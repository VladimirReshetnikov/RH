import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedCurve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFactorInputs
import IPRADerivations.Algebra.FiniteSeries.TwistDescent

/-! # Check the two curve identities with additional coefficient roots

An extension may supply the rescaling root used to check the norm.
The scalar-compatible retraction returns the dilation witness to the
coefficient ring where the degree divisibility test is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 2360000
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

theorem curve_extension_divisible (φ ψ : PTm 2) (p k F R S X d L a h B A J r s x y e z g W : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hd : Γ ⊢[PRAAx] le d k)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A)
    (low : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) A (FiniteSeries.wordBlock d L * two))
    (form : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) B)
    (ord : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) B (FiniteSeries.wordBlock d L))
    (maps : Γ ⊢[PRAAx] splitCoeffMap φ ψ (pw p k) F R S J r s x y)
    (eqs : Γ ⊢[PRAAx] extendedTwist φ p k J r s x d L e z g W
      (curveAtForm p k F R S X d L a h B) (clearedExp p k F R S X d L A (quo d two))) :
    Γ ⊢[PRAAx] degreeDivisible p F d L (correctedCurve p k F R S X d L a h B A) := by
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have src := curve_unit_series p k F R S X d L a h B hp hq hF hR form ord
  have exp := exponential_unit_series p k F R S X d L A hp hq hF hR supp low
  have inv := inverse_unit_series p k F R S X d L A hp hq hF hR supp low
  have cancel := cleared_exp_inverse p k F R S X d L A hp hq hF hR supp low
  have eq := dilation_of_extended_twist φ ψ p k F R S J r s x y d L e z g W _ _ _
    hp hk maps src exp inv cancel eqs
  unfold correctedCurve removeExponential
  dsimp only
  ipra_rw [eq] using [subst_degreeDivisible]
  exact degree_divisible_dilation _ _ _ _ _ _ hp hd

theorem curve_twist_divisible (p k F R S X d L a h B A e z g W : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hd : Γ ⊢[PRAAx] le d k)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A)
    (low : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) A (FiniteSeries.wordBlock d L * two))
    (form : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) B)
    (ord : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) B (FiniteSeries.wordBlock d L))
    (eqs : Γ ⊢[PRAAx] twistEquations p k F R S d L e z g W
      (curveAtForm p k F R S X d L a h B) (clearedExp p k F R S X d L A (quo d two))) :
    Γ ⊢[PRAAx] degreeDivisible p F d L (correctedCurve p k F R S X d L a h B A) := by
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have src := curve_unit_series p k F R S X d L a h B hp hq hF hR form ord
  have exp := exponential_unit_series p k F R S X d L A hp hq hF hR supp low
  have inv := inverse_unit_series p k F R S X d L A hp hq hF hR supp low
  have cancel := cleared_exp_inverse p k F R S X d L A hp hq hF hR supp low
  have eq := dilation_of_twist_equations p k F R S d L e z g W _ _ _ hp hk hF hR src exp inv cancel eqs
  unfold correctedCurve removeExponential
  dsimp only
  ipra_rw [eq] using [subst_degreeDivisible]
  exact degree_divisible_dilation _ _ _ _ _ _ hp hd

#print axioms curve_extension_divisible
#print axioms curve_twist_divisible

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
