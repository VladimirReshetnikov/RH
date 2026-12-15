import IPRADerivations.Algebra.FiniteSeries.RationalWordDilation
import IPRADerivations.Algebra.FiniteSeries.RationalRootWordRead

/-! # Read a positive power of a packed series with an integral prefactor

A single integral word table supplies the extra factor at all degrees.
Only the table of the series being raised to a power needs a comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)
open LeanProofs.IPRA.Analysis.RationalPolynomialPrimeIntegral (coefficients)
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem integral_word_power_read (p k F R S X d L A B D r e j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) (ha : Γ ⊢[PRAAx] coefficients p A (wordBlock d L))
    (hb : Γ ⊢[PRAAx] scaledWords p k F R S X d L B D)
    (hr : Γ ⊢[PRAAx] le one r) (w : Γ ⊢[PRAAx] word d L e j) (hj : Γ ⊢[PRAAx] le j d) :
    let q := pw p k
    let N := wordLength d L
    let C := integralWordTable p k F R S X d L A
    let W := wordDilation q F d L p (wordTable d L q F C)
    let P := jetMul q F R S N W (jetPower q F R S N D r)
    Γ ⊢[PRAAx] scaledEntry p k F R S X j (wordPowerRead d L (rationalWordTable d L A) B r e j)
      (entry P (wordIndex d L e j)) :=
  scaled_word_power_read _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hq hF hR
    (integral_word_dilation _ _ _ _ _ _ _ _ _ hp ha) hb hr w hj

#print axioms integral_word_power_read

end LeanProofs.IPRA.Algebra.FiniteSeries
