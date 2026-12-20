import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaSquareTerm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaNonsquareTerm

/-! Normalize the theta prefactor on both branches of the finite pair test. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPairNormalization

open_ipra
open TwistOddPartSquare (oddPart)
open TwistOddPartSquareTest (squarePairBit)
open TwistReflectedJacobiBound (magnitude)
open TwistThetaGaussianEnvelope (envelope weightNumerator weightDenominator)
open LeanProofs.IPRA.Analysis.WeightPowerInterpolation (weightBounds)
open TwistThetaSquareTerm (square_term_bound_of_weights)
open TwistThetaNonsquareTerm (nonsquare_term_bound_of_weights)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem normalize_nonsquare (p d r T U V L k : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (scale : Γ ⊢[PRAAx] le V (T*U))
    (bound : Γ ⊢[PRAAx] le (pw p (two*k)*pw r (succ (two*k))*pw U (num 6*k+num 4))
      (pw (L*d) (two*k)*pw V (num 6*k+num 4))) :
    Γ ⊢[PRAAx] le (pw (U*p) (two*k)*pw r (succ (two*k))*pw U (num 4))
      (pw (L*(T*T)*(V*d)) (two*k)*pw V (num 4)) := by
  have positiveU := Common.one_le_of_pos (DiophantineNumberTheory.Coprime.pos_of_eq_mul
    (Common.pos_of_one_le (le_trans hV scale)) (.eqRefl (T*U)))
  have raised : Γ ⊢[PRAAx] le (pw V (num 4*k)) (pw (T*U) (num 4*k)) := by
    ipra_pow_le with [scale]
  have scaled := mul_le_mul_right (pw (L*d) (two*k)*pw V (two*k+num 4)) raised
  have changeRhs : Γ ⊢[PRAAx] le (pw (L*d) (two*k)*pw V (num 6*k+num 4))
      (pw U (num 4*k)*(pw (L*(T*T)*(V*d)) (two*k)*pw V (num 4))) :=
    le_congr (by ipra_pow_eq) (by ipra_pow_eq) scaled
  apply Common.mul_cancel_le (pw_one_le positiveU (num 4*k))
  exact le_congr (by ipra_pow_eq) (.eqRefl _) (le_trans bound changeRhs)

/-- Both normalized branches for independently certified weights. -/
theorem normalized_pair_bounds_of_weights (T a b k U V Cₐ Dₐ Cᵦ Dᵦ : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) (hk : Γ ⊢[PRAAx] le two k)
    (hV : Γ ⊢[PRAAx] le one V) (scale : Γ ⊢[PRAAx] le V (T*U))
    (leftWeight : Γ ⊢[PRAAx] weightBounds (a*U) V Cₐ Dₐ)
    (rightWeight : Γ ⊢[PRAAx] weightBounds (b*U) V Cᵦ Dᵦ) :
    let P := magnitude (T*T) (oddPart (a*b))
    let L := two*succ (two*k)
    let N := U*(P*Cₐ*Cᵦ)
    let D := V*(Dₐ*Dᵦ)
    Γ ⊢[PRAAx]
      ((squarePairBit a b ≐ one) ⟶
        le (pw N (two*k)*pw (a*b) (k+two)*pw U (num 4)) (pw (T*T*D) (two*k)*pw V (num 4))) ⋏
      ((squarePairBit a b ≐ zero) ⟶
        le (pw N (two*k)*pw (a*b) (succ (two*k))*pw U (num 4)) (pw (L*(T*T)*D) (two*k)*pw V (num 4))) := by
  intro P L N D
  refine .andI ?_ ?_
  · ipra_enter [square] with [ha, hb, hk, hV, leftWeight, rightWeight]
    have raw := square_term_bound_of_weights (T*T) a b k U V Cₐ Dₐ Cᵦ Dᵦ ha hb hk hV
      leftWeight rightWeight square
    have bound : _ ⊢[PRAAx] le (pw (P*Cₐ*Cᵦ) (two*k)*pw (a*b) (k+two)*pw U (two*k+num 4))
        (pw (T*T*Dₐ*Dᵦ) (two*k)*pw V (two*k+num 4)) := raw
    exact le_congr (by ipra_pow_eq using [N]) (by ipra_pow_eq using [D]) bound
  · ipra_enter [nonsquare] with [ha, hb, hk, hV, scale, leftWeight, rightWeight]
    have raw := nonsquare_term_bound_of_weights (T*T) a b k U V Cₐ Dₐ Cᵦ Dᵦ ha hb hk hV
      leftWeight rightWeight nonsquare
    have bound : _ ⊢[PRAAx] le (pw (P*Cₐ*Cᵦ) (two*k)*pw (a*b) (succ (two*k))*pw U (num 6*k+num 4))
        (pw (L*Dₐ*Dᵦ) (two*k)*pw V (num 6*k+num 4)) := raw
    exact normalize_nonsquare (P*Cₐ*Cᵦ) (Dₐ*Dᵦ) (a*b) T U V L k hV scale
      (le_congr (.eqRefl _) (by ipra_pow_eq) bound)

/-- At the prefix length T², the weight includes the prefactor U/V.
Both bounds have residual factor (U/V)^(-2/k). The reciprocal products
retain their square and nonsquare exponents (k+2)/(2k) and (2k+1)/(2k),
respectively. The extra inverse square in the nonsquare case is bounded by T². -/
theorem normalized_pair_bounds (T a b k U V G H j Kₐ Kᵦ : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) (hk : Γ ⊢[PRAAx] le two k)
    (hV : Γ ⊢[PRAAx] le one V) (scale : Γ ⊢[PRAAx] le V (T*U))
    (hH : Γ ⊢[PRAAx] le one H) (hc : Γ ⊢[PRAAx] le (two*H) G) (hj : Γ ⊢[PRAAx] le j one)
    (hKₐ : Γ ⊢[PRAAx] le two Kₐ) (hKᵦ : Γ ⊢[PRAAx] le two Kᵦ) :
    let P := magnitude (T*T) (oddPart (a*b))
    let L := two*succ (two*k)
    let Cₐ := weightNumerator (a*U) V G H j Kₐ
    let Dₐ := weightDenominator (a*U) V G H j Kₐ
    let Cᵦ := weightNumerator (b*U) V G H j Kᵦ
    let Dᵦ := weightDenominator (b*U) V G H j Kᵦ
    let N := U*(P*Cₐ*Cᵦ)
    let D := V*(Dₐ*Dᵦ)
    Γ ⊢[PRAAx]
      ((squarePairBit a b ≐ one) ⟶
        le (pw N (two*k)*pw (a*b) (k+two)*pw U (num 4)) (pw (T*T*D) (two*k)*pw V (num 4))) ⋏
      ((squarePairBit a b ≐ zero) ⟶
        le (pw N (two*k)*pw (a*b) (succ (two*k))*pw U (num 4)) (pw (L*(T*T)*D) (two*k)*pw V (num 4))) :=
  normalized_pair_bounds_of_weights T a b k U V _ _ _ _ ha hb hk hV scale
    (envelope (a*U) V G H j Kₐ hV hH hc hj hKₐ)
    (envelope (b*U) V G H j Kᵦ hV hH hc hj hKᵦ)

#print axioms normalized_pair_bounds

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPairNormalization
