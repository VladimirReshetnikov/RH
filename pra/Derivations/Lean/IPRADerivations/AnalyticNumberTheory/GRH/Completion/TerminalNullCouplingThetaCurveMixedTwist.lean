import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveGridRatio
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveRatioSeed
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaLiftedCurveTwist

/-! # Integral twist at a mixed generator from the single action at α

The differential test and scalar balance refer to α. The
primitive residue and inverse tests refer to l + mα and
l² + δm². The two inductions and the power lift connect
these different speeds. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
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

theorem curve_mixed_twist (p k F R S X d a h α δ l m g b P e u : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d) (hk : Γ ⊢[PRAAx] le (succ d) k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (div : let q := pw p k
      Γ ⊢[PRAAx] indexDivisible p F (succ d)
        (jetRescale q F R S (succ d) X (translatedCoordinate p k F R S d a)))
    (hα : let q := pw p k
      Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) α ≐ α)
    (sqα : let q := pw p k
      Γ ⊢[PRAAx] coeffMul q F R S α α ≐ coeffScale q F (pred q) (coeffScalar q F R S δ))
    (odd : Γ ⊢[PRAAx] rem p two ≐ one) (hδ : Γ ⊢[PRAAx] neg (dvd p δ))
    (gen : let Z := mixedSpeed (pw p k) F R S l m α
      Γ ⊢[PRAAx] primitiveResidue p k F R S (coeffLift p k F R S Z) (pred (pw p two)))
    (inv : Γ ⊢[PRAAx] rem (g * mixedNorm δ l m) p ≐ one)
    (hP : Γ ⊢[PRAAx] entry P zero ≐ coeffUnit (pw p k) F R S)
    (norm : Γ ⊢[PRAAx] coeffScale (pw p k) F one h ≐ h)
    (he : let q := pw p k
      Γ ⊢[PRAAx] coeffScale q F (pred q) e ≐ coeffScale q F two u)
    (balance : let q := pw p k
      Γ ⊢[PRAAx] coeffAdd q F (coeffScale q F p u)
        (coeffMul q F R S (coeffPower q F R S α two) h) ≐ coeffScale q F δ h)
    (test :
      let q := pw p k
      let hq := le_trans hp.andE₁ (le_base_pw (le_trans (Common.one_le_succ d) hk))
      let c : TableContext Γ := ⟨q, F, R, S, d, hq, hF, hR⟩
      curveThetaTest c a (coeffZero q F) α δ b P (ofTable c (jetConst q F d e))) :
    let Z := mixedSpeed (pw p k) F R S l m α
    Γ ⊢[PRAAx] integralTwist p k F R S d two (coeffLift p k F R S Z) g
      (curveSeries p k F R S X d a h) := by
  intro Z
  let q := pw p k
  have le := le_trans (le_succ_self d) hk
  have hq := le_trans hp.andE₁ (le_base_pw (le_trans hd le))
  let T := curveSeries p k F R S X d a h
  have ht := curve_series_principal p k F R S X d a h hp hq hF hR
  have seed := curve_ratio_seed p k F R S X d a h α δ b P e u hp hd le hF hR div hP norm he balance test
  have ratio := curve_grid_ratio p k F R S X d a h α δ l m hp hd le hF hR div hα sqα odd hδ seed
  obtain ⟨W, act⟩ := (theta_ratio_dilation_iff p Z (mixedNorm δ l m) ht
    (Common.one_le_succ d)).mp ratio
  have eq := twist_quotient_lift p k F R S d Z g T _ W hp hd hk hF hR ht.fixed ht.init inv act
  refine .andI gen ?_
  ipra_rw [eq] using [subst_indexDivisible]
  exact index_divisible_dilation p k F d _ hp le

#print axioms curve_mixed_twist

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
