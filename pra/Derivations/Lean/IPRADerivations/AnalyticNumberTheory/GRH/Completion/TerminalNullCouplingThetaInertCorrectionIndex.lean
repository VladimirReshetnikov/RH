import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaEvaluateCorrection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaEulerCurve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSeriesTwist
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSlopeReconstruction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveSlope
import IPRADerivations.Algebra.FiniteSeries.SquareTwistIndex
import IPRADerivations.Algebra.FiniteSeries.SquareIntegralTwist
import IPRADerivations.Algebra.FiniteSeries.IdentityRetraction

/-! # Index divisibility of the corrected series in the inert case

Evaluate at one packed variable. The mapped twist and the projected
slopes give the Euler identity in the extension. Recover divisibility
in the base at the addresses of the pure powers of that variable. -/

set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 9500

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

theorem inert_correction_index (φ ψ f : PTm 2) (p F R S X d a h J r t x y Z g V c : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d+d)) F))
    (maps : Γ ⊢[PRAAx] splitCoeffMap φ ψ (pw p (d+d)) F R S J r t x y)
    (hg : Γ ⊢[PRAAx] neg (dvd p g))
    (res : Γ ⊢[PRAAx] inverseNormResidue p (d+d) J r t Z g V)
    (low : Γ ⊢[PRAAx] correctionOrder f (pw p (d+d)) F c)
    (rows : Γ ⊢[PRAAx] slopeRows f p (d+d) F R S X d a h (pred (pw p two)) c)
    (twist : Γ ⊢[PRAAx] integralTwist p (d+d) J r t d two (coeffLift p (d+d) J r t Z) g
      (jetMap φ (succ d) x (curveSeries p (d+d) F R S X d a h))) :
    Γ ⊢[PRAAx] indexDivisible p F (succ d)
      (correctedSeries f p (d+d) F R S X d (curveSeries p (d+d) F R S X d a h) c) := by
  let k := d+d
  let q := pw p k
  let L : PTm n := one
  let B := wordVariable q F R S d L zero
  let N := wordLength d L
  let A := taylorAt f q F R S N (succ d) B c
  let Y := curveSeries p k F R S X d a h
  let m := pred (pw p two)
  have hq := le_trans hp.andE₁ (le_base_pw (le_trans hd (le_add_right d d)))
  have pos := le_trans Common.one_le_two hq
  have hu : Γ ⊢[PRAAx] lt zero L := le_refl one
  have letter := word_variable_linear q F R S d L zero hu
  have form := letter.andE₁
  have hom := letter.andE₂
  have ord := word_linear_vanish _ _ _ _ _ hom
  have mask := taylor_at_support wordMask f (pairT d L) q F R S N (succ d) B c
    (word_mask_zero _ _) (word_support_closed _ _) form
  have vanish := taylor_at_vanish f q F R S N (succ d) B c _ _ ord low
  have eq := slope_agreement_of_rows f p k F R S X d L a h m c B hp hq hF hR form hom rows
  have slopes := curve_projected_slopes p k F R S X d L a h B A m hp hq hF hR mask vanish form hom eq
  have curve := eval_curve_series p k F R S X d L a h B hp hq hF hR form hom
  have src := curve_unit_series p k F R S X d L a h B hp hq hF hR form ord
  have inv := inverse_unit_series p k F R S X d L A hp hq hF hR mask vanish
  refine square_twist_index φ ψ p F R S d J r t x y Z g V Y _ _ _ _ hp hd hF hR maps hg res twist
    (jet_rescale_fixed _ _ _ _ _ _ _ hq hF hR)
    (jet_rescale_initial _ _ _ _ _ _ _ hq hF hR (split_series_initial _ _ _ _ _ _ _ _ hp hq hF hR))
    (jet_scale_one_product _ _ _ _ _ _ _ pos) curve ?_ src inv slopes
  exact (eval_corrected_series f p k F R S X d L Y c B hp hq hF hR form hom low).eqTrans
    (jet_mul_congr _ _ _ _ _ curve (.eqRefl _))

theorem internal_correction_index (f : PTm 2) (p F R S X d a h Z g c : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d+d)) F))
    (low : Γ ⊢[PRAAx] correctionOrder f (pw p (d+d)) F c)
    (rows : Γ ⊢[PRAAx] slopeRows f p (d+d) F R S X d a h (pred (pw p two)) c)
    (twist : Γ ⊢[PRAAx] squareIntegralTwist p (d+d) F R S d Z g (curveSeries p (d+d) F R S X d a h)) :
    Γ ⊢[PRAAx] indexDivisible p F (succ d)
      (correctedSeries f p (d+d) F R S X d (curveSeries p (d+d) F R S X d a h) c) := by
  have maps := identity_split_linear (pw p (d+d)) F R S zero zero hF hR
  refine inert_correction_index (var 0) (var 0) f p F R S X d a h F R S zero zero Z g _ c
    hp hd hF hR maps.andE₁ twist.andE₁ twist.andE₂.andE₁ low rows ?_
  unfold curveSeries jetRescale
  ipra_rw [jet_map_identity_sequence] using [subst_integralTwist]
  exact twist.andE₂.andE₂

#print axioms internal_correction_index
#print axioms inert_correction_index

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
