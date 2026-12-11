import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistPairCharacterBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussianEnvelope
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaWeightPower
import IPRADerivations.Foundations.PowerTactics

/-! A pointwise square-pair moment bound with only integer powers. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaSquareTerm

open_ipra
open TwistOddPartSquare (oddPart)
open TwistOddPartSquareTest (squarePairBit)
open TwistReflectedJacobiBound (magnitude)
open TwistThetaGaussianEnvelope (envelope weightNumerator weightDenominator)
open TwistThetaWeightPower (interpolate)

variable {n : ℕ} {Γ : List (Fm PTm n)}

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
      (pw (X*Dₐ*Dᵦ) (two*k)*pw V (two*k+num 4)) := by
  intro P Cₐ Dₐ Cᵦ Dᵦ
  have exponent : Γ ⊢[PRAAx] le (k+two) (two*(two*k)) := by ipra_le! with [hk]
  have weightAt (m K : PTm n) (hK : Γ ⊢[PRAAx] le two K) :=
    let C := weightNumerator (m*U) V G H j K
    let D := weightDenominator (m*U) V G H j K
    let bounds := envelope (m*U) V G H j K hV hH hc hj hK
    interpolate (m*U) V C D (two*k) (k+two) hV bounds.andE₂.andE₁ bounds.andE₂.andE₂ exponent
  have prefixBound : Γ ⊢[PRAAx] le P X :=
    ((TwistPairCharacterBounds.pair_bounds X a b k ha hb (le_trans (le_succ_self one) hk)).andE₁).impE square
  have character : Γ ⊢[PRAAx] le (pw P (two*k)) (pw X (two*k)) := by ipra_pow_le with [prefixBound]
  have aWeight : Γ ⊢[PRAAx] le (pw (a*U) (k+two)*pw Cₐ (two*k))
      (pw V (k+two)*pw Dₐ (two*k)) := weightAt a Kₐ hKₐ
  have bWeight : Γ ⊢[PRAAx] le (pw (b*U) (k+two)*pw Cᵦ (two*k))
      (pw V (k+two)*pw Dᵦ (two*k)) := weightAt b Kᵦ hKᵦ
  have doubled : Γ ⊢[PRAAx] two*(k+two) ≐ two*k+num 4 := by ipra_ring
  exact le_congr (by ipra_pow_eq with [doubled]) (by ipra_pow_eq with [doubled])
    (Common.mul_le_mul character (Common.mul_le_mul aWeight bWeight))

#print axioms square_term_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaSquareTerm
