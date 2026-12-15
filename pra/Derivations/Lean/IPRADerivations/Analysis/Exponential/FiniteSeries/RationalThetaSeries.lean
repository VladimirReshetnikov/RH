import IPRADerivations.Analysis.Exponential.FiniteSeries.RationalQuadraticSeries
import IPRADerivations.Algebra.DividedPowers.SignedThetaColumn

/-! # Rational coefficients from a fixed second-order theta equation

Correct the integer derivative series for X″ = 2 + 6X² + CX by
exp(h Z²/p). At fixed C and h the initial coefficients are independent
of the truncation. No modulus is used to form them. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Analysis.RationalQuadraticExponential

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequencePrefix (sameThrough)
open LeanProofs.IPRA.Algebra.DividedPowers.TableRing
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral)
open GaussianRationalSyntheticBounds (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def thetaSeries (p d C h : PTm n) := series p d (integerTheta 2 C d) h
ipra_subst thetaSeries [subst_series,subst_integerTheta]

theorem theta_series_at (p d C h m : PTm n) (hm : Γ ⊢[PRAAx] le m d) :
    Γ ⊢[PRAAx] entry (thetaSeries p d C h) m ≐ coefficient p m (integerTheta 2 C m) h :=
  (series_at _ _ _ _ _ hm).eqTrans
    (coefficient_prefix _ _ _ _ _ (integer_theta_prefix 2 C d m hm)).eqSymm

theorem theta_series_prefix (p d C h m : PTm n) (hm : Γ ⊢[PRAAx] le m d) :
    Γ ⊢[PRAAx] sameThrough (thetaSeries p m C h) (thetaSeries p d C h) m := by
  unfold sameThrough
  ipra_enter [hi] with [hm] using [subst_thetaSeries]
  exact (theta_series_at _ _ _ _ _ hi).eqTrans (theta_series_at _ _ _ _ _ (le_trans hi hm)).eqSymm

theorem theta_series_integral (p d C h m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h3 : Γ ⊢[PRAAx] le (succ two) p) (hm : Γ ⊢[PRAAx] le m d) :
    Γ ⊢[PRAAx] integral p (multiply (natCode (pw p m)) (entry (thetaSeries p d C h) m)) := by
  ipra_rw [theta_series_at p d C h m hm] using [RationalDeterminantPrimeIntegral.subst_integral,
    RationalArithmetic.subst_multiply]
  exact integral_coefficient _ _ _ _ hp h3

#print axioms theta_series_at
#print axioms theta_series_prefix
#print axioms theta_series_integral

end LeanProofs.IPRA.Analysis.RationalQuadraticExponential
