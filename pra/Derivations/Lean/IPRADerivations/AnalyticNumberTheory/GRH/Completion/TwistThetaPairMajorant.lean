import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaWeightedSamples
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPairOrder
import IPRADerivations.Analysis.Names.Rates.Order.GaussianNamedPositiveMajorant

/-! The actual timed theta pair is bounded by the observed positive
majorant of the appropriate reciprocal product. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPairMajorant

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianEulerPositiveScalingConstant (inverseF)
open GaussianNameArithmetic (multiplyF)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianNamedPositiveMajorant (majorantNumerator majorantDenominator bounded_scaled_at)
open TwistThetaWeightedSamples (sampleBody sampleData actual_timed_pair_bound)
open TwistThetaPairOrder (reciprocalData normalized_orders)
open TwistThetaGaussianEnvelope (weightNumerator weightDenominator envelope)
open TwistThetaCharacterFold (pairWeight)
open TwistReflectedJacobiBound (magnitude)
open TwistOddPartSquare (oddPart)
open TwistSquarePairIndex (leftIndex rightIndex squareBit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def observation (p k e U V a b : PTm n) : PTm n :=
  ap2 (multiplyF inverseF inverseF) p (reciprocalData k e U V a b)

/-- Both outcomes of the literal pair mask produce a positive norm
majorant at any observation precision of the original reciprocal names. -/
theorem pair_observation_bounds (f cut : PTm 2) (N T s U V G H j x k p : PTm n)
    (hk : Γ ⊢[PRAAx] le two k) (hV : Γ ⊢[PRAAx] le one V)
    (scale : Γ ⊢[PRAAx] le V (T*U)) (hH : Γ ⊢[PRAAx] le one H)
    (hG : Γ ⊢[PRAAx] le (two*H) G) (hj : Γ ⊢[PRAAx] le j one)
    (leftCut : Γ ⊢[PRAAx] le two (inst2 cut (quo s N) x))
    (rightCut : Γ ⊢[PRAAx] le two (inst2 cut (rem s N) x))
    (leftCoeff : Γ ⊢[PRAAx] bounded (inst2 f (quo s N) x) one one)
    (rightCoeff : Γ ⊢[PRAAx] bounded (inst2 f (rem s N) x) one one) :
    let a := leftIndex N s
    let b := rightIndex N s
    let term := qmul (radiusPoint U V)
      (pairWeight (sampleBody f cut) N (T*T) s (sampleData U V G H j x))
    let squareSample := observation p k (k+two) U V a b
    let nonsquareSample := observation p k (succ (two*k)) U V a b
    Γ ⊢[PRAAx]
      ((squareBit N s ≐ one) ⟶ bounded term
        (T*T*majorantNumerator squareSample p) (majorantDenominator squareSample p)) ⋏
      ((squareBit N s ≐ zero) ⟶ bounded term
        (two*succ (two*k)*(T*T)*majorantNumerator nonsquareSample p) (majorantDenominator nonsquareSample p)) := by
  intro a b term squareSample nonsquareSample
  let Kₐ := inst2 cut (quo s N) x
  let Kᵦ := inst2 cut (rem s N) x
  let Cₐ := weightNumerator (a*U) V G H j Kₐ
  let Dₐ := weightDenominator (a*U) V G H j Kₐ
  let Cᵦ := weightNumerator (b*U) V G H j Kᵦ
  let Dᵦ := weightDenominator (b*U) V G H j Kᵦ
  let P := magnitude (T*T) (oddPart (a*b))
  let R := U*(P*Cₐ*Cᵦ)
  let E := V*(Dₐ*Dᵦ)
  let L := two*succ (two*k)
  have ha : Γ ⊢[PRAAx] le one a := Common.one_le_succ (quo s N)
  have hb : Γ ⊢[PRAAx] le one b := Common.one_le_succ (rem s N)
  have pos := Common.pos_of_one_le (le_trans hV scale)
  have hT := Common.one_le_of_pos (DiophantineNumberTheory.Coprime.pos_of_eq_mul pos (mul_comm T U))
  have hTT := Common.one_le_mul T T hT hT
  have hL : Γ ⊢[PRAAx] le one L := Common.one_le_mul two (succ (two*k)) Common.one_le_two (Common.one_le_succ (two*k))
  have hDₐ := (envelope (a*U) V G H j Kₐ hV hH hG hj leftCut).andE₁
  have hDᵦ := (envelope (b*U) V G H j Kᵦ hV hH hG hj rightCut).andE₁
  have hE := Common.one_le_mul V (Dₐ*Dᵦ) hV (Common.one_le_mul Dₐ Dᵦ hDₐ hDᵦ)
  have raw : Γ ⊢[PRAAx] bounded term (U*P*Cₐ*Cᵦ) (V*Dₐ*Dᵦ) :=
    actual_timed_pair_bound f cut N T s U V G H j x hV hH hG hj leftCut rightCut leftCoeff rightCoeff
  have bound : Γ ⊢[PRAAx] bounded term R E :=
    bound_congr (.eqRefl _) (by dsimp only [R]; ipra_ring) (by dsimp only [E]; ipra_ring) raw
  have order := normalized_orders T a b k U V G H j Kₐ Kᵦ ha hb hk hV scale hH hG hj leftCut rightCut
  ipra_split
  · ipra_enter [square] with [hTT, hE, bound, order]
    exact bounded_scaled_at (multiplyF inverseF inverseF) (reciprocalData k (k+two) U V a b)
      term R E (T*T) p hE hTT bound (order.andE₁.impE square)
  · ipra_enter [nonsquare] with [hL, hTT, hE, bound, order]
    exact bounded_scaled_at (multiplyF inverseF inverseF) (reciprocalData k (succ (two*k)) U V a b)
      term R E (L*(T*T)) p hE (Common.one_le_mul L (T*T) hL hTT) bound (order.andE₂.impE nonsquare)

#print axioms pair_observation_bounds

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPairMajorant
