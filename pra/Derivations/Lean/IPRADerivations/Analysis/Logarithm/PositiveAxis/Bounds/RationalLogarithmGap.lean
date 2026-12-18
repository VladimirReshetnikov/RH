import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmCeiling
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalStrictFractions
import IPRADerivations.Analysis.Exponential.PositiveAxis.NamedValues.GaussianSignedExponentialRationalReflection
import IPRADerivations.Analysis.Stirling.Bounds.Multiplicative.GaussianStirlingMultiplicativeBoundsLog

/-! A ceiling at a signed numerator a has logarithm at most
(a+1)/D. The ceiling at a+2 is therefore strictly larger, even
after normalizing the two rational bounds for the Gram estimates. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra
open GaussianEulerPowerChartTimeOrder (order_trans)
open GaussianPositiveRationalLogarithm (fraction scalar_represents)
open GaussianSignedExponentialRationalReflection (signed_exponential_reflects_rational_order)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalValueBounds (crossLeft)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def raised (a : ZT n) := a+ZT.ofNat two

private theorem reverse_absurd {C : Fm PTm n} (D : PTm n) (a : ZT n)
    (hD : Γ ⊢[PRAAx] le one D)
    (back : Γ ⊢[PRAAx] le (top D (raised a)*bottom D a) (top D a*bottom D (raised a))) :
    Γ ⊢[PRAAx] C := by
  let u := top D a
  let v := bottom D a
  let U := top D (raised a)
  let V := bottom D (raised a)
  have hv := (paid D a hD).andE₁.andE₂
  have hV := (paid D (raised a) hD).andE₁.andE₂
  have cmp := RationalArithmetic.order_of_representations _ _ _ _ _ _
    (scalar_represents U V hV) (scalar_represents u v hv) hV hv (by ipra_zle sl back)
  have name := GaussianStirlingMultiplicativeBoundsLog.constant_order (fraction U V) (fraction u v) cmp
  have hi := order_trans _ _ _ _ _ _ (ceiling D (raised a)) name
  have lo := below _ _ _ _ (paid D a hD)
  have rev := signed_exponential_reflects_rational_order _ _ (order_trans _ _ _ _ _ _ hi lo)
  have wrong := RationalRepresentedUpper.to_signed _ _ _ _ _ _ _ _
    (normalize_preserves_value _ _ hD) (normalize_preserves_value _ _ hD)
    (RationalValueBounds.upper_of_order _ _ zero one rev)
  unfold RationalRepresentedUpper.left RationalRepresentedUpper.right raised at wrong
  have bad : Γ ⊢[PRAAx] zle (ZT.ofNat one) (ZT.ofNat zero) := by
    ipra_zle zsl wrong + sl hD
  exact lt_zero_absurd _ (le_congr (add_zero _) (zero_add _) bad)

theorem gap (D : PTm n) (a : ZT n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] lt (top D a*bottom D (raised a)) (top D (raised a)*bottom D a) := by
  ipra_cases (lt_or_le (top D a*bottom D (raised a)) (top D (raised a)*bottom D a))
    as [good,back] with [hD]
  · exact good
  · exact reverse_absurd D a hD back

theorem strict_raised {D A B : PTm n} {a : ZT n}
    (hd : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] under A B D a) :
    let u := normalize (ZT.ofNat A) B
    let v := normalize (ZT.ofNat (top D (raised a))) (bottom D (raised a))
    Γ ⊢[PRAAx] lt (crossLeft u v) (crossLeft v u) :=
  RationalValueBounds.strict_fractions h.andE₁.andE₂ (paid D (raised a) hd).andE₁.andE₂
    (strict_of_gap hd h (gap D a hd))

#print axioms gap
#print axioms strict_raised

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
