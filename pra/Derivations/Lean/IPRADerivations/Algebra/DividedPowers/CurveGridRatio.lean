import IPRADerivations.Algebra.DividedPowers.CurveMixedGrid
import IPRADerivations.Algebra.DividedPowers.MixedRatioRecovery

/-! # A theta ratio at every speed l + mα

Only the ratio at α is an input. The horizontal and vertical
inductions give the corrected ratios. At (δ,1) the identity
α² = −δ recovers the missing factor at 1 + α. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence subst_sequence sequence_decode)
open Coefficients OrdinaryRing

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}
open TableRing
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)

variable [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [UnitReduction]

theorem curve_grid_ratio (p k F R S X d a h α δ l m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d) (hk : Γ ⊢[PRAAx] le d k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (div : let q := pw p k
      Γ ⊢[PRAAx] indexDivisible p F (succ d)
        (jetRescale q F R S (succ d) X (translatedCoordinate p k F R S d a)))
    (hα : let q := pw p k
      Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) α ≐ α)
    (sqα : let q := pw p k
      Γ ⊢[PRAAx] coeffMul q F R S α α ≐ coeffScale q F (pred q) (coeffScalar q F R S δ))
    (odd : Γ ⊢[PRAAx] rem p two ≐ one) (hδ : Γ ⊢[PRAAx] neg (dvd p δ))
    (seed :
      let q := pw p k
      let hq := le_trans hp.andE₁ (le_base_pw (le_trans hd hk))
      let c : TableContext Γ := ⟨q, F, R, S, succ d, hq, hF, hR⟩
      let T := curveSeries p k F R S X d a h
      IsDilation c p (ofJet c (thetaRatio q F R S (succ d) T α δ))) :
    let q := pw p k
    let hq := le_trans hp.andE₁ (le_base_pw (le_trans hd hk))
    let c : TableContext Γ := ⟨q, F, R, S, succ d, hq, hF, hR⟩
    let T := curveSeries p k F R S X d a h
    IsDilation c p (ofJet c (gridRatio q F R S (succ d) T α δ l m)) := by
  intro q hq c T
  have hn := Common.one_le_succ (Γ := Γ) d
  have ht := curve_series_principal p k F R S X d a h hp hq hF hR
  have dx := translated_x_dilation p k F R S X d a hp hd hk hF hR div
  have pair := curve_series_addition p k F R S X d a h α (coeffScalar q F R S δ) hp hq hF hR
  have start : IsDilation c p (ofJet c (gridRatio q F R S (succ d) T α δ zero one)) := by
    rw [grid_ratio_zero_one c T α δ hα]
    exact seed
  have test (i j) := curve_mixed_iff p k F R S X d a h α δ i j hp hd hk hF hR
  have base := (test zero one).mpr (by rwa [mixed_ratio_zero_one α δ ht hn])
  have grid (i j) := (test i j).mp
    (curve_mixed_grid p k F R S X d a h α δ i j hp hd hk hF hR div hα base)
  have mix := mixed_ratio_recovery c p k _ T α δ rfl hp (le_trans hd hk) hn odd hδ ht hα sqα
    pair dx start (grid δ zero) (grid δ one)
  exact grid_ratio_dilation c p T α δ l m ht hn mix (grid l m)

#print axioms curve_grid_ratio

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
