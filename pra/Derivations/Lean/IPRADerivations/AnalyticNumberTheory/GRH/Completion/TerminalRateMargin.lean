import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateCeiling
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGramProducer
import IPRADerivations.Analysis.Exponential.PositiveAxis.NamedValues.GaussianSignedExponentialRationalReflection
import IPRADerivations.Analysis.Stirling.Bounds.Multiplicative.GaussianStirlingMultiplicativeBoundsLog

/-! A ceiling at a signed numerator a has logarithm at most
(a+1)/D. The ceiling at a+2 is therefore strictly larger, even
after normalizing the two rational bounds for the Gram estimates. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateMargin

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEulerPowerChartTimeOrder (order_trans)
open GaussianPositiveRationalLogarithm (fraction scalar_represents)
open GaussianSignedExponentialRationalReflection (signed_exponential_reflects_rational_order)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalValueBounds (crossLeft)
open TerminalGeneratorMargin (strict)
open TerminalGramProducer (ratio)
open TerminalRateCeiling (top bottom paid ceiling below)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def raised (a : ZT n) := a+ZT.ofNat two
def cap (D : PTm n) (a : ZT n) := ratio (top D a) (bottom D a)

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

theorem strict_cap (D : PTm n) (a : ZT n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] strict (cap D a) (cap D (raised a)) := by
  let v := bottom D a
  let V := bottom D (raised a)
  have hv := (paid D a hD).andE₁.andE₂
  have hV := (paid D (raised a) hD).andE₁.andE₂
  ipra_cases (lt_or_le (crossLeft (cap D a) (cap D (raised a)))
    (crossLeft (cap D (raised a)) (cap D a))) as [good,back] with [hD,hv,hV]
  · exact good
  · have bad := GaussianRationalMetric.comparison_to_cleared _ _ _ _ _ _
      (normalize_preserves_value (ZT.ofNat (top D (raised a))) V hV)
      (normalize_preserves_value (ZT.ofNat (top D a)) v hv) back
    exact reverse_absurd D a hD (le_congr (mul_comm _ _) (.eqRefl _) bad)

#print axioms gap
#print axioms strict_cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateMargin
