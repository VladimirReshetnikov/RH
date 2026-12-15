import IPRADerivations.Algebra.FiniteSeries.TwistSubstitution
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaPairResolution
import IPRADerivations.Algebra.FiniteSeries.TwistDescent
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedCurve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFactorInputs
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveConstant
import IPRADerivations.Algebra.FiniteSeries.MonomialOrder

/-! # From the quotient test to the twist of any matrix row -/

set_option autoImplicit false
set_option maxHeartbeats 1950000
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

theorem series_relation (p k F R S X d L a h P i e z g : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (test : Γ ⊢[PRAAx] integralTwist p k F R S d e z g (curveSeries p k F R S X d a h)) :
    let B := networkForm (pw p k) F R S d L P i
    let W := integralTwistAt p k F R S d L z g (curveSeries p k F R S X d a h) B
    Γ ⊢[PRAAx] twistRelation p k F R S d L e z g W (curveAtForm p k F R S X d L a h B) := by
  have supp := network_form_support (Γ := Γ) (pw p k) F R S d L P i
  have hom := network_form_homogeneous (Γ := Γ) (pw p k) F R S d L P i
  exact relation_of_integral_twist _ _ _ _ _ _ _ _ _ _ _ _ _ hp hq hF hR
    (jet_rescale_fixed _ _ _ _ _ _ _ hq hF hR)
    (jet_rescale_initial _ _ _ _ _ _ _ hq hF hR (split_series_initial _ _ _ _ _ _ _ _ hp hq hF hR))
    supp hom (eval_curve_series _ _ _ _ _ _ _ _ _ _ _ hp hq hF hR supp hom) test

theorem mapped_series_relation (f j : PTm 2) (p k F R S X d L a h P i J r t x y e z g : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (maps : Γ ⊢[PRAAx] splitCoeffMap f j (pw p k) F R S J r t x y)
    (test : Γ ⊢[PRAAx] integralTwist p k J r t d e z g
      (jetMap f (succ d) x (curveSeries p k F R S X d a h))) :
    let B := networkForm (pw p k) F R S d L P i
    let N := wordLength d L
    let Y := jetMap f (succ d) x (curveSeries p k F R S X d a h)
    let W := integralTwistAt p k J r t d L z g Y (jetMap f N x B)
    Γ ⊢[PRAAx] twistRelation p k J r t d L e z g W
      (jetMap f N x (curveAtForm p k F R S X d L a h B)) := by
  have supp := network_form_support (Γ := Γ) (pw p k) F R S d L P i
  have hom := network_form_homogeneous (Γ := Γ) (pw p k) F R S d L P i
  exact mapped_relation_of_integral_twist f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hp hq maps.andE₁ maps.andE₂.andE₁ maps.andE₂.andE₂.andE₁
    (jet_rescale_fixed _ _ _ _ _ _ _ hq hF hR)
    (jet_rescale_initial _ _ _ _ _ _ _ hq hF hR (split_series_initial _ _ _ _ _ _ _ _ hp hq hF hR))
    supp hom (eval_curve_series _ _ _ _ _ _ _ _ _ _ _ hp hq hF hR supp hom) test

#print axioms series_relation
#print axioms mapped_series_relation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
