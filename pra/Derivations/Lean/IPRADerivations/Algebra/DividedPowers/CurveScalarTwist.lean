import IPRADerivations.Algebra.FiniteSeries.PrimeScalarTwist
import IPRADerivations.Algebra.DividedPowers.OrdinaryRatioFactor
import IPRADerivations.Algebra.DividedPowers.CurveMixedGrid
import IPRADerivations.Algebra.FiniteSeries.IntegralTwist

/-! # Integral twists at prime-field scalar speeds

The horizontal induction at m = 0 starts at the two trivial
ratios. It gives the ratio at every integer speed w with exponent w².
Lifting this identity gives the twist at the prime-field lift of w.
No separate polynomial action on the theta series is needed. -/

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

theorem curve_scalar_ratio (p k F R S X d a h w : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d) (hk : Γ ⊢[PRAAx] le d k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (div : let q := pw p k
      Γ ⊢[PRAAx] indexDivisible p F (succ d)
        (jetRescale q F R S (succ d) X (translatedCoordinate p k F R S d a))) :
    let q := pw p k
    let hq := le_trans hp.andE₁ (le_base_pw (le_trans hd hk))
    let c : TableContext Γ := ⟨q, F, R, S, succ d, hq, hF, hR⟩
    let T := curveSeries p k F R S X d a h
    IsDilation c p (ofJet c (thetaRatio q F R S (succ d) T (coeffScalar q F R S w) (w*w))) := by
  intro q hq c T
  have hn := Common.one_le_succ (Γ := Γ) d
  have ht := curve_series_principal p k F R S X d a h hp hq hF hR
  have test i := curve_mixed_iff p k F R S X d a h zero zero i zero hp hd hk hF hR
  have row : Γ ⊢[PRAAx] curveMixedTest p k F R S X d a h zero zero w zero := by
    refine (curve_mixed_row _ _ _ _ _ _ _ _ _ _ _ _ _ hp hd hk hF hR div ?_ ?_).andE₁
    · apply (test zero).mpr
      rw [mixed_ratio_zero_zero zero zero ht hn]
      exact IsDilation.one _ _
    · apply (test one).mpr
      rw [mixed_ratio_one_zero zero zero ht hn]
      exact IsDilation.one _ _
  have ratio := (test w).mp row
  have norm : Γ ⊢[PRAAx] mixedNorm zero w zero ≐ w*w := by unfold mixedNorm; ipra_ring
  have e : Γ ⊢[PRAAx] gridRatio q F R S (succ d) T zero zero w zero ≐
      thetaRatio q F R S (succ d) T (coeffScalar q F R S w) (w*w) := by
    unfold gridRatio
    ipra_rw [mixed_speed_delta_zero _ _ _ _ _ _ (le_trans Common.one_le_two hq),norm]
      using [subst_thetaRatio]
  rwa [mixed_ratio_right_zero zero zero w ht hn,of_jet_congr c e] at ratio

theorem curve_scalar_twist (p k F R S X d a h w : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h3 : Γ ⊢[PRAAx] le (succ two) p)
    (hd : Γ ⊢[PRAAx] le one d) (hk : Γ ⊢[PRAAx] le (succ d) k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hw : Γ ⊢[PRAAx] neg (dvd p w))
    (gen : Γ ⊢[PRAAx] primitiveResidue p k F R S (primeLift p k F R S w) (pred (pw p one)))
    (div : let q := pw p k
      Γ ⊢[PRAAx] indexDivisible p F (succ d)
        (jetRescale q F R S (succ d) X (translatedCoordinate p k F R S d a))) :
    Γ ⊢[PRAAx] integralTwist p k F R S d one (primeLift p k F R S w) (inverseWeight p w)
      (curveSeries p k F R S X d a h) := by
  let q := pw p k
  let T := curveSeries p k F R S X d a h
  let z := coeffScalar q F R S w
  have le := le_trans (le_succ_self d) hk
  have pos := le_trans hd le
  have hq := le_trans hp.andE₁ (le_base_pw pos)
  have ht := curve_series_principal p k F R S X d a h hp hq hF hR
  have ratio := curve_scalar_ratio p k F R S X d a h w hp hd le hF hR div
  obtain ⟨W, act⟩ := (theta_ratio_dilation_iff p z (w*w) ht (Common.one_le_succ d)).mp ratio
  have eq := twist_quotient_lift p k F R S d z (inverseWeight p w) T (w*w) W
    hp hd hk hF hR ht.fixed ht.init (inverse_weight_square p w hp h3 hw) act
  have lift := coeff_lift_scalar p k F R S w hp pos hF hR hw
  refine .andI gen ?_
  ipra_rw [lift.eqSymm,eq] using [subst_indexDivisible,subst_twistQuotient]
  exact index_divisible_dilation p k F d _ hp le

#print axioms curve_scalar_ratio
#print axioms curve_scalar_twist

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
