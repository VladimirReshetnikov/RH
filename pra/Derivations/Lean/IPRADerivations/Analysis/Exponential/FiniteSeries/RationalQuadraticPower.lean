import IPRADerivations.Analysis.Exponential.FiniteSeries.RationalQuadraticSeries
import IPRADerivations.Algebra.FiniteSeries.RationalRootPower

/-! # Modular powers of a rational quadratic exponential series

For p at least three the degree-dependent clearing condition holds for
every input table. The root and precision are independent of the table. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.Analysis.RationalQuadraticExponential

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_congr)
open RationalDeterminantPrimeIntegral (integral)
open private integral_congr from IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral
open GaussianRationalSyntheticBounds (natCode)
open RationalPolynomialPowers (power)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem series_prefix (p k F R S X d A h B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h3 : Γ ⊢[PRAAx] le (succ two) p)
    (eq : Γ ⊢[PRAAx] B ≐ scaledRationalSeries p k F R S X d (series p d A h)) :
    Γ ⊢[PRAAx] scaledPrefix p k F R S X (succ d) (series p d A h) B := by
  unfold scaledPrefix
  ipra_enter [hi] with [hp,h3,eq] using
    [subst_prime,subst_scaledEntry,subst_entry,subst_scaledRationalSeries,subst_series]
  have hm := Common.le_of_lt_succ hi
  refine .andI ?_ ((entry_congr eq (.eqRefl _)).eqTrans (scaled_rational_at _ _ _ _ _ _ _ _ _ hm))
  exact integral_congr _ (multiply_congr (.eqRefl _) (series_at _ _ _ _ _ hm))
    (integral_coefficient _ _ _ _ hp h3)

theorem series_power [ModularCoefficients] (p k F R S X d A h B K : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h3 : Γ ⊢[PRAAx] le (succ two) p)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) (hk : Γ ⊢[PRAAx] le one K)
    (eq : Γ ⊢[PRAAx] B ≐ scaledRationalSeries p k F R S X d (series p d A h)) :
    Γ ⊢[PRAAx] scaledPrefix p k F R S X (succ d) (power (series p d A h) d K)
      (jetPower (pw p k) F R S (succ d) B K) :=
  scaled_prefix_power _ _ _ _ _ _ _ _ _ _ _ hp hq hF hR
    (series_prefix _ _ _ _ _ _ _ _ _ _ hp h3 eq) (le_refl _) hk

#print axioms series_prefix
#print axioms series_power

end LeanProofs.IPRA.Analysis.RationalQuadraticExponential
