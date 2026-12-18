import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicUpper
import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.HarmonicDyadic
import IPRADerivations.Foundations.StrictBinaryLength

/-! # Bounding the harmonic logarithm by the binary length

Subtract the harmonic sum at the starting mesh before counting
dyadic intervals. The bound then depends on the argument alone. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.HarmonicBinaryLength

open_ipra
open LeanProofs.IPRA.Foundations.StrictBinaryLength (strictBinaryLength le_two_pow_strictBinaryLength)
open HarmonicChebyshev (S_mono)
open HarmonicDyadic (harmonicLogNumerator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem log_num_le_cutoff (M F N k : PTm n) (hk : Γ ⊢[PRAAx] le N (pw two k)) :
    Γ ⊢[PRAAx] le (harmonicLogNumerator M N F) (k*F) :=
  Order.monus_le_of_le_add (le_trans (S_mono F (mul_le_mul_left M hk))
    (HarmonicUpper.scaled_dyadic_bounds M F k).andE₁)

theorem log_num_le_digits (M F N : PTm n) :
    Γ ⊢[PRAAx] le (harmonicLogNumerator M N F) (strictBinaryLength N*F) :=
  log_num_le_cutoff M F N _ (le_two_pow_strictBinaryLength N)

theorem square_le_digits (M F N : PTm n) :
    let j := strictBinaryLength N
    let A := harmonicLogNumerator M N F
    Γ ⊢[PRAAx] le (A*A) (j*j*(F*F)) := by
  intro j A
  have h := log_num_le_digits (Γ := Γ) M F N
  exact le_congr (.eqRefl _) (by ipra_ring) (Common.mul_le_mul h h)

#print axioms log_num_le_cutoff
#print axioms square_le_digits

end LeanProofs.IPRA.AnalyticNumberTheory.HarmonicBinaryLength
