import IPRADerivations.Analysis.Euler.HarmonicLogarithms.Algebra.GaussianHarmonicIntegerExponential
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.RationalNonnegativePowerOrder
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmRate
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalPrescribedRate
import IPRADerivations.Core.OrderTactics

/-! # Cancelling a positive power in a rational logarithmic bound

The logarithm of the power and the scaled constant are both products
by the same positive integer. Order reflection for the two product
names cancels that integer without changing the mesh or rounding. -/

set_option autoImplicit false
set_option maxHeartbeats 720000

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra
open GaussianGammaCanonicalExponent (constantF constant_regular)
open GaussianHarmonicIntegerExponential (row_source scaled_to_original_exponent)
open GaussianHarmonicLogarithmPower (original_logarithm_power)
open GaussianNameEquivalence (cross_symm cross_trans)
open GaussianNamedNaturalScaleOrder (reflect_order)
open GaussianNamedRealOrderTransport (transport)
open GaussianPositiveRationalLogarithm (logF name_regular source)
open RationalNonnegativePowerOrder (natural_power_order_reflect)
open private natural_constant_product from
  IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmRate

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B D : PTm n} {a : ZT n}

/-- Converse to `power` for a positive exponent. Positivity of both
bases follows from positivity of the powered fraction. -/
theorem under_of_power (p : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] under (pw A p) (pw B p) D (ZT.ofNat p*a)) :
    Γ ⊢[PRAAx] under A B D a := by
  have pos (x : PTm n) (hx : Γ ⊢[PRAAx] le one (pw x p)) : Γ ⊢[PRAAx] le one x :=
    natural_power_order_reflect one x p hp (le_congr (pw_base_one p).eqSymm (.eqRefl _) hx)
  have src : Γ ⊢[PRAAx] source A B := .andI (pos A h.andE₁.andE₁) (pos B h.andE₁.andE₂)
  have row := row_source A B src.andE₁ src.andE₂
  have logs := cross_trans _ _ _ _ _ _ (original_logarithm_power A B p src)
    (scaled_to_original_exponent p A B B A row)
  refine .andI src (reflect_order logF constantF p _ _ hp (name_regular A B src) (constant_regular _) ?_)
  exact transport _ _ _ _ _ _ _ _ (cross_symm _ _ _ _ logs)
    (cross_symm _ _ _ _ (natural_constant_product p D a hd)) h.andE₂

/-- Remove a priced rational factor and a positive exponent together.
The product, the factor and the conclusion may use independent scales. -/
theorem under_cancel_power (p : PTm n) {U V G T : PTm n} {b c : ZT n}
    (hp : Γ ⊢[PRAAx] le one p) (hg : Γ ⊢[PRAAx] le one G)
    (ht : Γ ⊢[PRAAx] le one T) (hd : Γ ⊢[PRAAx] le one D)
    (cap : Γ ⊢[PRAAx] under (pw A p*V) (pw B p*U) G a)
    (price : Γ ⊢[PRAAx] under U V T b)
    (fit : Γ ⊢[PRAAx] zle ((ZT.ofNat T*a+ZT.ofNat G*b)*ZT.ofNat D)
      (ZT.ofNat p*c*ZT.ofNat (G*T))) :
    Γ ⊢[PRAAx] under A B D c := by
  have both := Common.one_le_mul _ _ hg ht
  have h := product both
    (change_scale hg both cap (b := ZT.ofNat T*a) (by ipra_ring))
    (change_scale ht both price (b := ZT.ofNat G*b) (by ipra_ring))
  have pos : Γ ⊢[PRAAx] source (pw A p) (pw B p) :=
    .andI (OrderTactics.one_le_of_mul_left cap.andE₁.andE₁)
      (OrderTactics.one_le_of_mul_left cap.andE₁.andE₂)
  exact under_of_power p hp hd (under_scaled both hd (under_mono pos h (by ipra_le 0)) fit)

#print axioms under_of_power
#print axioms under_cancel_power

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
