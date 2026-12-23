import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicDyadicSharp
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SumReindex
import IPRADerivations.Foundations.StrictBinaryLength

/-! # The harmonic logarithm with an endpoint correction

The gap between 17/24 and 3/4 pays for an additional 1/B at every
mesh B ≥ 24. The truncated difference also covers b = 0. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.HarmonicUpper

open_ipra
open LeanProofs.IPRA.Foundations.StrictBinaryLength
  (strictBinaryLength strictBinaryLength_positive le_two_pow_strictBinaryLength)
open Harmonic (S hB)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sharp_log_cutoff (B F b d : PTm n) (hb : Γ ⊢[PRAAx] le b (pw two d)) :
    Γ ⊢[PRAAx] le (num 24*monus (S (B*b) F) (S B F)) (num 17*d*F) := by
  have upper := SumReindex.sum_le_bound hB (x := F) (mul_le_mul_left B hb)
  exact le_congr (Common.monus_scale _ _ _) (.eqRefl _)
    (Order.monus_le_of_le_add (le_trans (mul_le_mul_left (num 24) upper)
      (sharp_scaled_dyadic B F d)))

theorem sharp_log_digits (B F b : PTm n) :
    Γ ⊢[PRAAx] le (num 24*monus (S (B*b) F) (S B F)) (num 17*strictBinaryLength b*F) :=
  sharp_log_cutoff B F b _ (le_two_pow_strictBinaryLength b)

theorem log_digits_with_endpoint (B F b : PTm n) (mesh : Γ ⊢[PRAAx] le (num 24) B) :
    Γ ⊢[PRAAx] le (num 4*(B*monus (S (B*b) F) (S B F)+F))
      (num 3*strictBinaryLength b*(B*F)) := by
  apply Common.mul_cancel_le (Common.one_le_succ (Γ := Γ) (num 5))
  ipra_le 𝔞 B*sl (sharp_log_digits B F b) + 𝔞 F*sl mesh +
    𝔞 (B*F)*sl (strictBinaryLength_positive b)

#print axioms sharp_log_cutoff
#print axioms sharp_log_digits
#print axioms log_digits_with_endpoint

end LeanProofs.IPRA.AnalyticNumberTheory.HarmonicUpper
