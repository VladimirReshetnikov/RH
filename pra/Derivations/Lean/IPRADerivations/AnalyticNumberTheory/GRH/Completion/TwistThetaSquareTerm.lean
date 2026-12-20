import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistPairCharacterBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussianEnvelope
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.WeightPowerInterpolation
import IPRADerivations.Foundations.PowerTactics

/-! A pointwise square-pair moment bound with only integer powers. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaSquareTerm

open_ipra
open TwistOddPartSquare (oddPart)
open TwistOddPartSquareTest (squarePairBit)
open TwistReflectedJacobiBound (magnitude)
open TwistThetaGaussianEnvelope (envelope weightNumerator weightDenominator)
open LeanProofs.IPRA.Analysis.WeightPowerInterpolation (weightBounds interpolate_of_bounds)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The reflected square term bound for two independently certified weights. -/
theorem square_term_bound_of_weights (X a b k U V Cₐ Dₐ Cᵦ Dᵦ : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) (hk : Γ ⊢[PRAAx] le two k)
    (hV : Γ ⊢[PRAAx] le one V)
    (leftWeight : Γ ⊢[PRAAx] weightBounds (a*U) V Cₐ Dₐ)
    (rightWeight : Γ ⊢[PRAAx] weightBounds (b*U) V Cᵦ Dᵦ)
    (square : Γ ⊢[PRAAx] squarePairBit a b ≐ one) :
    let P := magnitude X (oddPart (a*b))
    Γ ⊢[PRAAx] le (pw (P*Cₐ*Cᵦ) (two*k)*pw (a*b) (k+two)*pw U (two*k+num 4))
      (pw (X*Dₐ*Dᵦ) (two*k)*pw V (two*k+num 4)) := by
  intro P
  have exponent : Γ ⊢[PRAAx] le (k+two) (two*(two*k)) := by ipra_le! with [hk]
  have prefixBound : Γ ⊢[PRAAx] le P X :=
    ((TwistPairCharacterBounds.pair_bounds X a b k ha hb (le_trans (le_succ_self one) hk)).andE₁).impE square
  have character : Γ ⊢[PRAAx] le (pw P (two*k)) (pw X (two*k)) := by ipra_pow_le with [prefixBound]
  have aWeight := interpolate_of_bounds (a*U) V Cₐ Dₐ (two*k) (k+two) hV leftWeight exponent
  have bWeight := interpolate_of_bounds (b*U) V Cᵦ Dᵦ (two*k) (k+two) hV rightWeight exponent
  have doubled : Γ ⊢[PRAAx] two*(k+two) ≐ two*k+num 4 := by ipra_ring
  exact le_congr (by ipra_pow_eq with [doubled]) (by ipra_pow_eq with [doubled])
    (Common.mul_le_mul character (Common.mul_le_mul aWeight bWeight))

/-- At a square pair, pay for the reflected character by the prefix length.
The two finite Taylor cutoffs can be chosen independently. -/
theorem square_term_bound (X a b k U V G H j Kₐ Kᵦ : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) (hk : Γ ⊢[PRAAx] le two k)
    (hV : Γ ⊢[PRAAx] le one V) (hH : Γ ⊢[PRAAx] le one H)
    (hc : Γ ⊢[PRAAx] le (two*H) G) (hj : Γ ⊢[PRAAx] le j one)
    (hKₐ : Γ ⊢[PRAAx] le two Kₐ) (hKᵦ : Γ ⊢[PRAAx] le two Kᵦ)
    (square : Γ ⊢[PRAAx] squarePairBit a b ≐ one) :
    let P := magnitude X (oddPart (a*b))
    let Cₐ := weightNumerator (a*U) V G H j Kₐ
    let Dₐ := weightDenominator (a*U) V G H j Kₐ
    let Cᵦ := weightNumerator (b*U) V G H j Kᵦ
    let Dᵦ := weightDenominator (b*U) V G H j Kᵦ
    Γ ⊢[PRAAx] le (pw (P*Cₐ*Cᵦ) (two*k)*pw (a*b) (k+two)*pw U (two*k+num 4))
      (pw (X*Dₐ*Dᵦ) (two*k)*pw V (two*k+num 4)) :=
  square_term_bound_of_weights X a b k U V _ _ _ _ ha hb hk hV
    (envelope (a*U) V G H j Kₐ hV hH hc hj hKₐ)
    (envelope (b*U) V G H j Kᵦ hV hH hc hj hKᵦ)
    square

#print axioms square_term_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaSquareTerm
