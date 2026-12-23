import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmCappedPower

/-! # Raising a rational radius to a computed logarithmic ceiling

The exponent belongs to the radius. Moving the ceiling allows a
zero value. Taking the logarithm additionally needs nonvanishing. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianRationalMetric (bounded)
open RationalGaussianEmbedding (embed)
open RationalPrimeValuation (nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q A B D : PTm n} {a : ZT n}

theorem bounded_at_rate (k : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (rate : Γ ⊢[PRAAx] under A B D a) (h : Γ ⊢[PRAAx] bounded q (pw A k) (pw B k)) :
    Γ ⊢[PRAAx] bounded q (pw (top D a) k) (pw (bottom D a) k) :=
  bounded_radius_mono _ _ _ _ _ (pw_one_le rate.andE₁.andE₂ k)
    (pw_one_le (paid D a hd).andE₁.andE₂ k)
    (le_congr (pw_mul_bases _ _ k) (pw_mul_bases _ _ k) (pw_le_pw k (fits A B D a hd rate))) h

/-- A bound by a powered radius gives a logarithmic bound on a further
power of the scalar. The two exponents contribute multiplicatively. -/
theorem log_of_power_cap (e P : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (hq : Γ ⊢[PRAAx] nonzero q) (cap : Γ ⊢[PRAAx] bounded (embed q) (pw A e) (pw B e))
    (rate : Γ ⊢[PRAAx] under A B D a) :
    Γ ⊢[PRAAx] logBound q P D (ZT.ofNat (e*P)*a) := by
  have log := log_of_cap q P _ _ D _ hd hq cap (power e hd rate)
  refine under_weaken hd log (IntOrder.zle_congr rfl ?_ (IntOrder.zle_refl _))
  simp only [ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_mul,map_mul]
  ring

#print axioms log_of_power_cap
#print axioms bounded_at_rate

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
