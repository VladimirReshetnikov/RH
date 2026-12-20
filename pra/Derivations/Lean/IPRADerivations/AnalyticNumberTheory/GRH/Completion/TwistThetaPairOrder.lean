import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPairNormalization
import IPRADerivations.Analysis.Euler.PositiveAxis.PositiveScaling.GaussianEulerInversePowerRebase

/-! Read the two exponent-cleared theta comparisons as native order
against products of the original inverse power names. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPairOrder

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianGammaCanonicalExponent (constantF)
open GaussianNamedPositiveExponentialOrder (realOrder)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator)
open GaussianEulerPositiveScalingConstant (inverseF inverseData source)
open GaussianEulerInversePowerRebase (order_of_product_cleared)
open GaussianNameArithmetic (multiplyF multiplyData)
open TwistThetaGaussianEnvelope (weightNumerator weightDenominator envelope)
open TwistThetaPairNormalization (normalized_pair_bounds_of_weights)
open WeightPowerInterpolation (weightBounds)
open TwistOddPartSquare (oddPart)
open TwistOddPartSquareTest (squarePairBit)
open TwistReflectedJacobiBound (magnitude)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def reciprocalData (k e U V a b : PTm n) : PTm n :=
  multiplyData inverseF inverseF (inverseData (radiusNumerator (num 4)) (two*k) U V)
    (inverseData (radiusNumerator e) (two*k) (a*b) one)

private theorem original_order (N D k e U V a b : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hTime : Γ ⊢[PRAAx] source (two*k) U V)
    (hPair : Γ ⊢[PRAAx] source (two*k) (a*b) one)
    (clear : Γ ⊢[PRAAx] le (pw N (two*k)*pw (a*b) e*pw U (num 4))
      (pw D (two*k)*pw V (num 4))) :
    Γ ⊢[PRAAx] realOrder constantF (multiplyF inverseF inverseF) (radiusPoint N D)
      (reciprocalData k e U V a b) :=
  order_of_product_cleared N D (num 4) e (two*k) U V (a*b) one hD hTime hPair
    (le_congr (by ipra_pow_eq) (by ipra_pow_eq) clear)

/-- Native reciprocal orders for independently certified pair weights. -/
theorem normalized_orders_of_weights (T a b k U V Cₐ Dₐ Cᵦ Dᵦ : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) (hk : Γ ⊢[PRAAx] le two k)
    (hV : Γ ⊢[PRAAx] le one V) (scale : Γ ⊢[PRAAx] le V (T*U))
    (leftWeight : Γ ⊢[PRAAx] weightBounds (a*U) V Cₐ Dₐ)
    (rightWeight : Γ ⊢[PRAAx] weightBounds (b*U) V Cᵦ Dᵦ) :
    let P := magnitude (T*T) (oddPart (a*b))
    let N := U*(P*Cₐ*Cᵦ)
    let D := V*(Dₐ*Dᵦ)
    let L := two*succ (two*k)
    Γ ⊢[PRAAx]
      ((squarePairBit a b ≐ one) ⟶
        realOrder constantF (multiplyF inverseF inverseF)
          (radiusPoint N (T*T*D)) (reciprocalData k (k+two) U V a b)) ⋏
      ((squarePairBit a b ≐ zero) ⟶
        realOrder constantF (multiplyF inverseF inverseF)
          (radiusPoint N (L*(T*T)*D)) (reciprocalData k (succ (two*k)) U V a b)) := by
  intro P N D L
  have pos := Common.pos_of_one_le (le_trans hV scale)
  have hU := Common.one_le_of_pos (DiophantineNumberTheory.Coprime.pos_of_eq_mul pos (.eqRefl (T*U)))
  have hT := Common.one_le_of_pos (DiophantineNumberTheory.Coprime.pos_of_eq_mul pos (mul_comm T U))
  have hk₁ := le_trans Common.one_le_two hk
  have hf := Common.one_le_mul two k Common.one_le_two hk₁
  have hTime : Γ ⊢[PRAAx] source (two*k) U V := .andI hf (.andI hU hV)
  have hPair : Γ ⊢[PRAAx] source (two*k) (a*b) one :=
    .andI hf (.andI (Common.one_le_mul a b ha hb) (le_refl one))
  have hD := Common.one_le_mul V (Dₐ*Dᵦ) hV
    (Common.one_le_mul Dₐ Dᵦ leftWeight.andE₁ rightWeight.andE₁)
  have hTT := Common.one_le_mul T T hT hT
  have hL : Γ ⊢[PRAAx] le one L := Common.one_le_mul two (succ (two*k)) Common.one_le_two (Common.one_le_succ (two*k))
  have sqDen := Common.one_le_mul (T*T) D hTT hD
  have nsDen := Common.one_le_mul (L*(T*T)) D (Common.one_le_mul L (T*T) hL hTT) hD
  have guards := normalized_pair_bounds_of_weights T a b k U V Cₐ Dₐ Cᵦ Dᵦ ha hb hk hV scale leftWeight rightWeight
  ipra_split
  · ipra_enter [square] with [guards, hTime, hPair, sqDen]
    exact original_order N (T*T*D) k (k+two) U V a b sqDen hTime hPair (guards.andE₁.impE square)
  · ipra_enter [nonsquare] with [guards, hTime, hPair, nsDen]
    exact original_order N (L*(T*T)*D) k (succ (two*k)) U V a b nsDen hTime hPair (guards.andE₂.impE nonsquare)

/-- The timed radius from the original finite Gaussian weights, divided
by the appropriate branch constant, lies below the product of the
original reciprocal time and pair weights. -/
theorem normalized_orders (T a b k U V G H j Kₐ Kᵦ : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) (hk : Γ ⊢[PRAAx] le two k)
    (hV : Γ ⊢[PRAAx] le one V) (scale : Γ ⊢[PRAAx] le V (T*U))
    (hH : Γ ⊢[PRAAx] le one H) (hG : Γ ⊢[PRAAx] le (two*H) G) (hj : Γ ⊢[PRAAx] le j one)
    (hKₐ : Γ ⊢[PRAAx] le two Kₐ) (hKᵦ : Γ ⊢[PRAAx] le two Kᵦ) :
    let P := magnitude (T*T) (oddPart (a*b))
    let Cₐ := weightNumerator (a*U) V G H j Kₐ
    let Dₐ := weightDenominator (a*U) V G H j Kₐ
    let Cᵦ := weightNumerator (b*U) V G H j Kᵦ
    let Dᵦ := weightDenominator (b*U) V G H j Kᵦ
    let N := U*(P*Cₐ*Cᵦ)
    let D := V*(Dₐ*Dᵦ)
    let L := two*succ (two*k)
    Γ ⊢[PRAAx]
      ((squarePairBit a b ≐ one) ⟶
        realOrder constantF (multiplyF inverseF inverseF)
          (radiusPoint N (T*T*D)) (reciprocalData k (k+two) U V a b)) ⋏
      ((squarePairBit a b ≐ zero) ⟶
        realOrder constantF (multiplyF inverseF inverseF)
          (radiusPoint N (L*(T*T)*D)) (reciprocalData k (succ (two*k)) U V a b)) :=
  normalized_orders_of_weights T a b k U V _ _ _ _ ha hb hk hV scale
    (envelope (a*U) V G H j Kₐ hV hH hG hj hKₐ)
    (envelope (b*U) V G H j Kᵦ hV hH hG hj hKᵦ)

#print axioms normalized_orders_of_weights
#print axioms normalized_orders

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPairOrder
