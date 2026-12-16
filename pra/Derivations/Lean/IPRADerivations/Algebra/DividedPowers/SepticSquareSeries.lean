import IPRADerivations.Algebra.DividedPowers.SepticSquareInteger
import IPRADerivations.Algebra.DividedPowers.RationalCurveSeries
import IPRADerivations.Analysis.Exponential.FiniteSeries.RationalQuadraticRatio

/-! # The same rational series at three and in the quartic classes

The signed recurrence is fixed before choosing the prime or precision.
Use the presentation of exp(2Z²) with numerator six and denominator
three to compare the actual tables with the case at three. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot)
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (primePowerInverse)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le)
open LeanProofs.IPRA.Analysis.RationalQuadraticExponential (series subst_series series_ratio)
open LeanProofs.IPRA.PTm (num)
open TableRing Coefficients

variable {n : ℕ} {Γ : List (Fm PTm n)}

def septicRationalSeries (d : PTm n) :=
  series (num 3) d (integerTheta 56 septicLinear d) (pairT (num 6) zero)
ipra_subst septicRationalSeries [subst_series,subst_integerTheta,subst_septicLinear,num]

theorem septic_series_ratio (p d : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] series p d (integerTheta 56 septicLinear d) (pairT (two*p) zero) ≐
      septicRationalSeries d := by
  have three : Γ ⊢[PRAAx] le one (num 3 : PTm n) := num_le (a := 1) (b := 3) (by decide)
  refine (series_ratio p (num 3) two d _ hp three).eqTrans ?_
  have six : Γ ⊢[PRAAx] two * (num 3 : PTm n) ≐ num 6 := by ipra_ring
  unfold septicRationalSeries
  ipra_rw [six] using [subst_series]

variable [Coefficients] [ModularCoefficients]

theorem septic_square_series (p : PTm n) (prime : Γ ⊢[PRAAx] LeanProofs.IPRA.AnalyticNumberTheory.Primes.prime p)
    (mod4 : Γ ⊢[PRAAx] rem p (num 4) ≐ one) (ns : Γ ⊢[PRAAx] noRoot p (num 7))
    (k F R S X d a h : PTm n) (hk : Γ ⊢[PRAAx] le one k) (hd : Γ ⊢[PRAAx] le one d)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (weight : Γ ⊢[PRAAx] septicWeightEquation p k F R S a h) :
    let q := pw p k
    let hq := le_trans prime.andE₁ (le_base_pw hk)
    let c : TableContext Γ := ⟨q,F,R,S,d,hq,hF,hR⟩
    constantTable c a ^ 4 = 63 →
    ∃ z : PTm n,
      let w := coeffScale q F (primePowerInverse p k (num 28)) (coeffPower q F R S z (num 3))
      Γ ⊢[PRAAx] coeffPower q F R S z (num 4) ≐ coeffScale q F (num 28) (coeffUnit q F R S) ⋏
        coeffMul q F R S w z ≐ coeffUnit q F R S ⋏
        jetRescale q F R S (succ d) z (curveSeries p k F R S X d a h) ≐
          scaledRationalSeries p k F R S X d (septicRationalSeries d) := by
  intro q hq c root
  obtain ⟨z, data⟩ := septic_square_integer_at p k F R S d a h prime mod4 ns hk hd hF hR weight root
  refine ⟨z, .andI data.andE₁ (.andI data.andE₂.andE₁ ?_)⟩
  refine (curve_rational_rescale p k F R S X d a h z (integerTheta 56 septicLinear d)
    (pairT (two*p) zero) prime hq hF hR data.andE₂.andE₂.andE₁ data.andE₂.andE₂.andE₂).eqTrans ?_
  ipra_rw [septic_series_ratio p d (le_trans Common.one_le_two prime.andE₁)]
    using [subst_scaledRationalSeries]

#print axioms septic_series_ratio
#print axioms septic_square_series

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
