import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPositiveLaplaceTailPayment

/-! The zeroth full-window coefficient already pays the positive mass.
Choose the scalar exponential truncation before the disk precision and
retain the cap and a unit error at every later Taylor cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 630000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPositiveLaplaceFiniteStep

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianDominantPairAlgebra (radiusPoint radius_congr)
open GaussianPositiveRadiusFiniteSum (rowBounds)
open GaussianPositiveRealArithmetic (positiveTerms)
open GaussianRationalExponentialTail (cutoff cutoff_positive precisionDenominator)
open GaussianRationalFiniteSum (sum)
open GaussianRationalMetric (distanceBounded)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrimeRemainderPositiveLaplaceCauchyPayment (cauchyCaps cauchy_at cauchyAt cauchy_term_cap shifted_prefix_cap_from_cauchy)
open GaussianFiniteLaplaceMoments (positive_prefix_order shiftedPrefix)
open PrimeRemainderPositiveLaplaceTail (argumentBounds)
open PrimeRemainderPositiveLaplaceTailPayment (later_exponential_quadrature_distance)
open RationalArgmin (rationalLE rationalLE_congr transitive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export GaussianFiniteLaplaceMoments (zeroth_column_mass)

/-- The full zeroth coefficient bound also bounds the weight of any
shorter integration window on which the same positive rows are used. -/
theorem mass_cap_from_cauchy (weight argument : PTm 2) (M N J x B p : PTm n)
    (hMN : Γ ⊢[PRAAx] le M N) (hJ : Γ ⊢[PRAAx] le one J)
    (hw : Γ ⊢[PRAAx] positiveTerms weight N x)
    (h : Γ ⊢[PRAAx] cauchyCaps weight argument N J x B p) :
    Γ ⊢[PRAAx] rationalLE (fstT (sum weight M x)) (fstT (radiusPoint (B+one) one)) := by
  have cauchy : Γ ⊢[PRAAx] cauchyAt weight argument zero N x B p := cauchy_at weight argument N J x B p zero h hJ
  have paid : Γ ⊢[PRAAx] le (num 4*zero) p := le_congr (mul_zero (num 4)).eqSymm (.eqRefl _) (zero_le p)
  have combined := transitive cauchy (cauchy_term_cap B p zero paid)
  have mass := rationalLE_congr (congrFst (zeroth_column_mass weight argument N x))
    (congrFst (radius_congr (.eqRefl (B+one)) (pw_zero two))) combined
  exact transitive (positive_prefix_order weight M N x hMN hw) mass

/-- An explicit finite leftward step. The independently chosen disk
precision pays the needed Taylor orders, while the zeroth Cauchy
coefficient pays the later scalar exponential tails. -/
theorem finite_positive_step (weight argument : PTm 2) (M N x B U p k : PTm n)
    (hMN : Γ ⊢[PRAAx] le M N)
    (hw : Γ ⊢[PRAAx] positiveTerms weight N x)
    (ha : Γ ⊢[PRAAx] positiveTerms argument N x)
    (weightRadius : Γ ⊢[PRAAx] rowBounds weight weight M x x)
    (argumentBound : Γ ⊢[PRAAx] argumentBounds argument M x U) :
    let t := binaryLength (B+one)
    let J := cutoff U t
    (Γ ⊢[PRAAx] le (num 4*J) p) →
    (Γ ⊢[PRAAx] cauchyCaps weight argument N J x B p) →
    (Γ ⊢[PRAAx] rationalLE (fstT (shiftedPrefix weight argument M J x)) (fstT (radiusPoint (two*(B+one)) one)) ⋏
      distanceBounded (shiftedPrefix weight argument M (J+k) x) (shiftedPrefix weight argument M J x) one one) := by
  intro t J hp h
  have hJ : Γ ⊢[PRAAx] le one J := cutoff_positive U t
  have mass := mass_cap_from_cauchy weight argument M N J x B p hMN hJ hw h
  have pay : Γ ⊢[PRAAx] le (B+one) (precisionDenominator t) :=
    le_trans (binary_length_correct (B+one)).andE₁ (pw_le_pw_exp Common.one_le_two (le_add_right t (num 3)))
  exact .andI (shifted_prefix_cap_from_cauchy weight argument M N J x B p hMN hw ha hp h)
    (later_exponential_quadrature_distance weight argument M x U t k (B+one) weightRadius argumentBound mass pay)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPositiveLaplaceFiniteStep
