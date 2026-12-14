import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveJetDilation
import IPRADerivations.Algebra.DividedPowers.OrdinaryRatioFactor

/-! # The initial ratio from one polynomial test

The dilation of the rescaled parameter passes through the
theta polynomial. Consequently the normalized ratio at α is
in the image of dilation before any lift of the speed. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Algebra.DividedPowers
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)
open DividedPowers.TableRing DividedPowers.OrdinaryRing

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem curve_ratio_seed (p k F R S X d a h α δ b P e u : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d) (hk : Γ ⊢[PRAAx] le d k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (div : let q := pw p k
      Γ ⊢[PRAAx] indexDivisible p F (succ d)
        (jetRescale q F R S (succ d) X (translatedCoordinate p k F R S d a)))
    (hP : Γ ⊢[PRAAx] entry P zero ≐ coeffUnit (pw p k) F R S)
    (norm : Γ ⊢[PRAAx] coeffScale (pw p k) F one h ≐ h)
    (he : let q := pw p k
      Γ ⊢[PRAAx] coeffScale q F (pred q) e ≐ coeffScale q F two u)
    (balance : let q := pw p k
      Γ ⊢[PRAAx] coeffAdd q F (coeffScale q F p u)
        (coeffMul q F R S (coeffPower q F R S α two) h) ≐ coeffScale q F δ h)
    (test :
      let q := pw p k
      let hq := le_trans hp.andE₁ (le_base_pw (le_trans hd hk))
      let c : TableContext Γ := ⟨q, F, R, S, d, hq, hF, hR⟩
      curveThetaTest c a (coeffZero q F) α δ b P (ofTable c (jetConst q F d e))) :
    let q := pw p k
    let hq := le_trans hp.andE₁ (le_base_pw (le_trans hd hk))
    let c : TableContext Γ := ⟨q, F, R, S, succ d, hq, hF, hR⟩
    let T := curveSeries p k F R S X d a h
    IsDilation c p (ofJet c (thetaRatio q F R S (succ d) T α δ)) := by
  intro q hq c T
  have ht := curve_series_principal p k F R S X d a h hp hq hF hR
  have act := curve_series_factor p k F R S X d a h α δ b P e u hp hq hF hR hP norm he balance test
  have lift := translated_factor_dilation p k F R S X d a (succ (succ b)) P hp hq hF hR hd div
  refine (theta_ratio_dilation_iff p α δ ht (Common.one_le_succ d)).mpr ?_
  exact ⟨_, act.eqTrans (jet_mul_congr _ _ _ _ _ (.eqRefl _) lift.eqSymm)⟩

#print axioms curve_ratio_seed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
