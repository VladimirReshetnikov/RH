import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.HarmonicChebyshev

/-! # Reading a dyadic lower bound from a harmonic sum

At mesh 2^k the first k dyadic blocks contribute at least k/2
in addition to the first term. The remaining terms may be dropped. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.HarmonicSieve

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem dyadic_mesh {J k D C W : PTm n}
    (long : Γ ⊢[PRAAx] le (pw two k) J)
    (sum : Γ ⊢[PRAAx] le (Harmonic.S J (pw two k) * D) (C * pw two k * W)) :
    Γ ⊢[PRAAx] le ((two + k) * D) (two * C * W) := by
  have low := Harmonic.dyadic (Γ := Γ) (dvd_refl (pw two k))
  have grow := HarmonicChebyshev.S_mono (pw two k) long
  apply Common.mul_cancel_le (pw_one_le Common.one_le_two k)
  ipra_le 𝔞 D * sl low + 2 * 𝔞 D * sl grow + 2 * sl sum

#print axioms dyadic_mesh

end LeanProofs.IPRA.AnalyticNumberTheory.HarmonicSieve
