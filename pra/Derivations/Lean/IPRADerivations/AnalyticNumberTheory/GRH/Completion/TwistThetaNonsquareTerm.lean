import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistPairCharacterBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussianEnvelope
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.WeightPowerInterpolation
import IPRADerivations.Foundations.PowerTactics

/-! A pointwise nonsquare moment bound with only integer powers. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNonsquareTerm

open_ipra
open TwistOddPartSquare (oddPart)
open TwistOddPartSquareTest (squarePairBit)
open TwistReflectedJacobiBound (magnitude)
open TwistThetaGaussianEnvelope (envelope weightNumerator weightDenominator)
open LeanProofs.IPRA.Analysis.WeightPowerInterpolation (weightBounds interpolate_of_bounds)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem combine (a b U V P L Cₐ Cᵦ Dₐ Dᵦ k : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (character : Γ ⊢[PRAAx] le (pw P (two*k)) (pw L (two*k)*pw (a*b) (succ k)))
    (weightA : Γ ⊢[PRAAx] le (pw (a*U) (num 3*k+two)*pw Cₐ (two*k))
      (pw V (num 3*k+two)*pw Dₐ (two*k)))
    (weightB : Γ ⊢[PRAAx] le (pw (b*U) (num 3*k+two)*pw Cᵦ (two*k))
      (pw V (num 3*k+two)*pw Dᵦ (two*k))) :
    Γ ⊢[PRAAx] le (pw (P*Cₐ*Cᵦ) (two*k)*pw (a*b) (succ (two*k))*pw U (num 6*k+num 4))
      (pw (L*Dₐ*Dᵦ) (two*k)*pw V (num 6*k+num 4)) := by
  have split : Γ ⊢[PRAAx] num 3*k+two ≐ succ (two*k)+succ k := by ipra_ring
  have doubled : Γ ⊢[PRAAx] two*(num 3*k+two) ≐ num 6*k+num 4 := by ipra_ring
  have raw := Common.mul_le_mul character (Common.mul_le_mul weightA weightB)
  apply Common.mul_cancel_le (pw_one_le (Common.one_le_mul a b ha hb) (succ k))
  exact le_congr (by ipra_pow_eq with [split, doubled]) (by ipra_pow_eq with [doubled]) raw

/-- The reflected nonsquare term bound for two independently certified weights. -/
theorem nonsquare_term_bound_of_weights (X a b k U V Cₐ Dₐ Cᵦ Dᵦ : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) (hk : Γ ⊢[PRAAx] le two k)
    (hV : Γ ⊢[PRAAx] le one V)
    (leftWeight : Γ ⊢[PRAAx] weightBounds (a*U) V Cₐ Dₐ)
    (rightWeight : Γ ⊢[PRAAx] weightBounds (b*U) V Cᵦ Dᵦ)
    (nonsquare : Γ ⊢[PRAAx] squarePairBit a b ≐ zero) :
    let P := magnitude X (oddPart (a*b))
    let L := two*succ (two*k)
    Γ ⊢[PRAAx] le (pw (P*Cₐ*Cᵦ) (two*k)*pw (a*b) (succ (two*k))*pw U (num 6*k+num 4))
      (pw (L*Dₐ*Dᵦ) (two*k)*pw V (num 6*k+num 4)) := by
  intro P L
  have exponent : Γ ⊢[PRAAx] le (num 3*k+two) (two*(two*k)) := by ipra_le! with [hk]
  have pair := (TwistPairCharacterBounds.pair_bounds X a b k ha hb (le_trans (le_succ_self one) hk)).andE₂.impE
    nonsquare
  exact combine a b U V P L Cₐ Cᵦ Dₐ Dᵦ k ha hb pair
    (interpolate_of_bounds (a*U) V Cₐ Dₐ (two*k) (num 3*k+two) hV leftWeight exponent)
    (interpolate_of_bounds (b*U) V Cᵦ Dᵦ (two*k) (num 3*k+two) hV rightWeight exponent)

/-- At a nonsquare pair, multiply the reflected character magnitude by the
two actual finite Gaussian weights. The cancelled factor is (ab)^(k+1).
The two finite Taylor cutoffs can be chosen independently. -/
theorem nonsquare_term_bound (X a b k U V G H j Kₐ Kᵦ : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) (hk : Γ ⊢[PRAAx] le two k)
    (hV : Γ ⊢[PRAAx] le one V) (hH : Γ ⊢[PRAAx] le one H)
    (hc : Γ ⊢[PRAAx] le (two*H) G) (hj : Γ ⊢[PRAAx] le j one)
    (hKₐ : Γ ⊢[PRAAx] le two Kₐ) (hKᵦ : Γ ⊢[PRAAx] le two Kᵦ)
    (nonsquare : Γ ⊢[PRAAx] squarePairBit a b ≐ zero) :
    let P := magnitude X (oddPart (a*b))
    let L := two*succ (two*k)
    let Cₐ := weightNumerator (a*U) V G H j Kₐ
    let Dₐ := weightDenominator (a*U) V G H j Kₐ
    let Cᵦ := weightNumerator (b*U) V G H j Kᵦ
    let Dᵦ := weightDenominator (b*U) V G H j Kᵦ
    Γ ⊢[PRAAx] le (pw (P*Cₐ*Cᵦ) (two*k)*pw (a*b) (succ (two*k))*pw U (num 6*k+num 4))
      (pw (L*Dₐ*Dᵦ) (two*k)*pw V (num 6*k+num 4)) :=
  nonsquare_term_bound_of_weights X a b k U V _ _ _ _ ha hb hk hV
    (envelope (a*U) V G H j Kₐ hV hH hc hj hKₐ)
    (envelope (b*U) V G H j Kᵦ hV hH hc hj hKᵦ)
    nonsquare

#print axioms nonsquare_term_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNonsquareTerm
