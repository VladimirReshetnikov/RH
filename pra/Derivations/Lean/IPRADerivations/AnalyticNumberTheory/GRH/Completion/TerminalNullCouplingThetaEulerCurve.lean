import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSeriesUnits
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaEulerDilation
import IPRADerivations.Algebra.FiniteSeries.EulerSeeds
import IPRADerivations.Algebra.FiniteSeries.TwistDescent
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.PhiLower

/-! # Apply the projected logarithmic derivative test at one form

The inert branch may use extra coefficient roots. Only the final
dilation descends along the additive retraction. -/

set_option autoImplicit false
set_option maxHeartbeats 2350000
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
open ModularArithmetic (prime_not_dvd_pred_power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem curve_prime_euler_divisible (p F R S X d L a h B A w W U : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d+d)) F))
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p (d+d)) F (wordLength d L) A)
    (low : Γ ⊢[PRAAx] jetVanish (pw p (d+d)) F (wordLength d L) A (FiniteSeries.wordBlock d L * two))
    (form : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p (d+d)) F (wordLength d L) B)
    (ord : Γ ⊢[PRAAx] jetVanish (pw p (d+d)) F (wordLength d L) B (FiniteSeries.wordBlock d L))
    (odd : Γ ⊢[PRAAx] rem p two ≐ one) (hw : Γ ⊢[PRAAx] neg (dvd p w))
    (tests : Γ ⊢[PRAAx] eulerMatch p (d+d) F R S d L one
      (primeLift p (d+d) F R S w) (inverseWeight p w) W
      (curveAtForm p (d+d) F R S X d L a h B) (inverseCorrection p (d+d) F R S X d L A) U) :
    Γ ⊢[PRAAx] degreeDivisible p F d L (correctedCurve p (d+d) F R S X d L a h B A) := by
  have hk := le_trans hd (le_add_right d d)
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have src := curve_unit_series p (d+d) F R S X d L a h B hp hq hF hR form ord
  have inv := inverse_unit_series p (d+d) F R S X d L A hp hq hF hR supp low
  have data := prime_euler_test p (d+d) F R S d L w W _ _ U hp hk hF hR
    (PhiLower.three_le_of_odd_prime hp odd) hw src inv tests
  have eq := dilation_of_euler_twist p F R S d L _ _ _ _ W _ hp hd hF hR
    (prime_not_dvd_pred_power p one hp (le_refl _)) src inv
    data.andE₁ data.andE₂.andE₁ data.andE₂.andE₂
  unfold correctedCurve removeExponential
  dsimp only
  ipra_rw [eq] using [subst_degreeDivisible]
  exact degree_divisible_dilation _ _ _ _ _ _ hp (le_add_right d d)

theorem curve_square_euler_divisible (φ ψ : PTm 2) (p F R S X d L a h B A J r t x y Z g V W U : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d+d)) F))
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p (d+d)) F (wordLength d L) A)
    (low : Γ ⊢[PRAAx] jetVanish (pw p (d+d)) F (wordLength d L) A (FiniteSeries.wordBlock d L * two))
    (form : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p (d+d)) F (wordLength d L) B)
    (ord : Γ ⊢[PRAAx] jetVanish (pw p (d+d)) F (wordLength d L) B (FiniteSeries.wordBlock d L))
    (maps : Γ ⊢[PRAAx] splitCoeffMap φ ψ (pw p (d+d)) F R S J r t x y)
    (hg : Γ ⊢[PRAAx] neg (dvd p g)) (res : Γ ⊢[PRAAx] inverseNormResidue p (d+d) J r t Z g V)
    (tests : Γ ⊢[PRAAx] eulerMatch p (d+d) J r t d L two (coeffLift p (d+d) J r t Z) g W
      (jetMap φ (wordLength d L) x (curveAtForm p (d+d) F R S X d L a h B))
      (jetMap φ (wordLength d L) x (inverseCorrection p (d+d) F R S X d L A)) U) :
    Γ ⊢[PRAAx] degreeDivisible p F d L (correctedCurve p (d+d) F R S X d L a h B A) := by
  have hk := le_trans hd (le_add_right d d)
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have src := curve_unit_series p (d+d) F R S X d L a h B hp hq hF hR form ord
  have inv := inverse_unit_series p (d+d) F R S X d L A hp hq hF hR supp low
  have hom := maps.andE₂.andE₂.andE₁
  have pair := maps.andE₂.andE₂.andE₂
  have Y := word_unit_series_map φ _ _ _ _ _ _ _ _ _ _ _ _ hom src
  have H := word_unit_series_map φ _ _ _ _ _ _ _ _ _ _ _ _ hom inv
  have data := square_euler_test p (d+d) J r t d L Z g V W _ _ U hp hk maps.andE₁ maps.andE₂.andE₁
    hg res Y H tests
  have ext := dilation_of_euler_twist p J r t d L _ _ _ _ W _ hp hd maps.andE₁ maps.andE₂.andE₁
    (prime_not_dvd_pred_power _ _ hp Common.one_le_two) Y H
    data.andE₁ data.andE₂.andE₁ data.andE₂.andE₂
  have eq := word_dilation_descent_product _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (le_trans Common.one_le_two hq) pair.andE₁ pair.andE₂
    ((jet_map_mul φ _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ext)
  unfold correctedCurve removeExponential
  dsimp only
  ipra_rw [eq] using [subst_degreeDivisible]
  exact degree_divisible_dilation _ _ _ _ _ _ hp (le_add_right d d)

#print axioms curve_prime_euler_divisible
#print axioms curve_square_euler_divisible

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
