import IPRADerivations.Algebra.DividedPowers.QuadraticTaylorProduct
import IPRADerivations.Analysis.Exponential.FiniteSeries.RationalQuadraticSeries

/-! # Rescale a curve and compare its entire series with a rational Taylor table -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)
open LeanProofs.IPRA.Analysis
open FiniteExponential (powerCode signedResidue subst_signedResidue signed_power_agreement)
open RationalPrimeDivisibility
open RationalDeterminantPrimeIntegral (integral_normalize)
open RationalQuadraticExponential

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem weighted_rational_series (p k F R S X d T A h : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (rows : Γ ⊢[PRAAx] weightedRows p k F R S T A d) :
    let q := pw p k
    let V := scalarImage q F R S (signedResidue p k h)
    Γ ⊢[PRAAx] jetRescale q F R S (succ d) X
      (jetMul q F R S (succ d) T (quadraticSeries p k F R S d V)) ≐
      scaledRationalSeries p k F R S X d (series p d A h) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hp,hq,hF,hR,rows] using [pw,subst_prime,subst_weightedRows,
    subst_jetRescale,subst_jetMul,subst_quadraticSeries,subst_scalarImage,subst_signedResidue,
    subst_scaledRationalSeries,subst_series]
  have hm := Common.le_of_lt_succ hi
  refine (weighted_taylor_at _ _ _ _ _ _ _ _ _ _ _ hp hq hF hR rows hm).eqTrans ?_
  refine .eqTrans ?_ (scaled_rational_at _ _ _ _ _ _ _ _ _ hm).eqSymm
  exact (taylor_rational_at _ _ _ _ _ _ _ _ _ _ hp (series_at _ _ _ _ _ hm)).andE₂

theorem curve_rational_series (p k F R S X d a A h : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (rows : let q := pw p k
      Γ ⊢[PRAAx] rawTaylorRows p k F R S (curveHistory q F R S a (coeffZero q F) d) A d) :
    let q := pw p k
    let V := scalarImage q F R S (signedResidue p k h)
    Γ ⊢[PRAAx] curveSeries p k F R S X d a V ≐
      scaledRationalSeries p k F R S X d (series p d A h) :=
  weighted_rational_series _ _ _ _ _ _ _ _ _ _ hp hq hF hR
    (weighted_rows_of_raw _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) rows)

theorem curve_rational_rescale (p k F R S X d a V z A h : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (rows : let q := pw p k
      let T := sequence readT (succ d) (clearedCurve p k F R S a (coeffZero q F) d)
      Γ ⊢[PRAAx] weightedRows p k F R S (jetRescale q F R S (succ d) z T) A d)
    (weight : let q := pw p k
      Γ ⊢[PRAAx] coeffMul q F R S (coeffPower q F R S z two) V ≐
        scalarImage q F R S (signedResidue p k h)) :
    let q := pw p k
    Γ ⊢[PRAAx] jetRescale q F R S (succ d) z (curveSeries p k F R S X d a V) ≐
      scaledRationalSeries p k F R S X d (series p d A h) := by
  let q := pw p k
  let T := sequence readT (succ d) (clearedCurve p k F R S a (coeffZero q F) d)
  refine (jet_rescale_comm q F R S (succ d) z X _ hq hF hR).eqTrans ?_
  refine .eqTrans ?_ (weighted_rational_series _ _ _ _ _ _ _ _ _ _ hp hq hF hR rows)
  refine jet_rescale_congr _ _ _ _ _ (.eqRefl _) ?_
  refine (jet_rescale_mul q F R S (succ d) z T _ hq hF hR).eqTrans ?_
  refine jet_mul_congr _ _ _ _ _ (.eqRefl _) ?_
  refine (quadratic_rescale p k F R S d z V hq hF hR).eqTrans ?_
  ipra_rw [weight] using [subst_quadraticSeries]

#print axioms weighted_rational_series
#print axioms curve_rational_series
#print axioms curve_rational_rescale

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
