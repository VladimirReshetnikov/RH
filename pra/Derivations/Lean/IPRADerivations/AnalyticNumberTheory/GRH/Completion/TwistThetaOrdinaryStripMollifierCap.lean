import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryStripMollifierScore
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripMollifierPolynomialCap
import IPRADerivations.Core.OrderTactics

/-! The selected ordinary Möbius polynomial satisfies the strip mollifier
radius required by the original detector margin. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryStripMollifierCap

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (re)
open GaussianCoefficientNameBounds (unit)
open GaussianEulerIntegrandName (coefficient)
open GaussianGammaEulerHeadShift (shifted)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open TwistChoiceSelection (parameters)
open TwistThetaDetectorGrid (meshFactor mesh_factor_positive)
open TwistThetaLeftMellinFineCells (powerPrecision)
open TwistThetaMellinAffinePower (centered)
open TwistThetaOrdinaryAmplitudes (mobiusBody mobius_unit_amplitudes)
open TwistThetaPrimitiveCatalogueWidth (selector selectorData)
open TwistThetaStripMollifierPolynomialCap (mollifierPolynomial approximationCost polynomial_bound)
open TwistThetaTruncationGrid (coefficientCutoff)
open TwistThetaWidthRefinedScores (widthPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Both the original unmarked selector and the finite upper time address
are retained in the literal ordinary strip polynomial. -/
theorem ordinary_unmarked_polynomial_bound (i q a k width s p₀ p z E R H J w W U B M L r pPower : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hW : Γ ⊢[PRAAx] le one width) (hsize : Γ ⊢[PRAAx] le two (q*width))
    (large : Γ ⊢[PRAAx] le (num 48) (pw (q*width) k))
    (hR : Γ ⊢[PRAAx] le one R) (hH : Γ ⊢[PRAAx] le (num 4) H)
    (clock₀ : Γ ⊢[PRAAx] le (widthPrecision q k width) p₀) (clock : Γ ⊢[PRAAx] le (widthPrecision q k width) p)
    (off : Γ ⊢[PRAAx] inst2 selector (succ i) (parameters q a (selectorData q k width s p₀ z)) ≐ zero)
    (hPower : Γ ⊢[PRAAx] GaussianEulerUpperPowerCoefficients.source w W B)
    (hStrip : Γ ⊢[PRAAx] GaussianEulerLowerPowerCoefficients.source (shifted w B) U B two)
    (right : Γ ⊢[PRAAx] zle (re w) (ZT.ofNat B))
    (disk : Γ ⊢[PRAAx] bounded (coefficient (shifted w B) B) M one)
    (lowClock : Γ ⊢[PRAAx] le r (powerPrecision (pw (q*width) k) H)) (highClock : Γ ⊢[PRAAx] le r pPower) :
    let T := pw (q*width) k
    let N := coefficientCutoff T
    let K := meshFactor T N
    let V := (T*K)*R
    let X := (q*width)*(q*width)
    (Γ ⊢[PRAAx] le two V) →
    (Γ ⊢[PRAAx] le (TwistThetaLeftMellinPolynomialGrid.logCap K T R) L) →
    (Γ ⊢[PRAAx] le (TwistThetaRightMellinPolynomial.logCap (pred V+succ J) V) L) →
    (Γ ⊢[PRAAx] le (pred V+succ J) (U*V)) → (Γ ⊢[PRAAx] le (approximationCost T U) (unit r)) →
    (Γ ⊢[PRAAx] bounded (evaluate (mollifierPolynomial mobiusBody J (N+E) i K T R one p zero z M L r)
      (centered (shifted w B) B)) (X+num 3) one) := by
  intro T N K V X hV lowLogs highLogs room budget
  have hT : Γ ⊢[PRAAx] le one T := le_trans (by ipra_le!) large
  have hN : Γ ⊢[PRAAx] le one (N+E) := by ipra_pos with [hT] using [N,coefficientCutoff]
  have hK := mesh_factor_positive T N hT
  have hH₁ := le_trans (by ipra_le! : Γ ⊢[PRAAx] le one (num 4)) hH
  have score := TwistThetaOrdinaryStripMollifierScore.ordinary_unmarked_mollifier_score
    i q a k width s p₀ p z E R H hq hW hsize large hR hH clock₀ clock off
  have bounds := polynomial_bound mobiusBody J (N+E) i K T R one p zero z H w W U B M L r pPower (monus X one)
    hN hK hT hR (le_refl one) hH₁ (mobius_unit_amplitudes (N+E) zero) hV hPower hStrip right disk lowLogs highLogs
    lowClock highClock room budget score
  have hX : Γ ⊢[PRAAx] le one X := by ipra_pos using [X]
  have reserve := eq_add_of_le hX
  have read : Γ ⊢[PRAAx] monus X one+num 4 ≐ X+num 3 :=
    (by ipra_ring : Γ ⊢[PRAAx] monus X one+num 4 ≐ (one+monus X one)+num 3).eqTrans
      (congrAdd reserve.eqSymm (.eqRefl (num 3)))
  exact bound_congr (.eqRefl _) read (.eqRefl _) bounds

#print axioms ordinary_unmarked_polynomial_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryStripMollifierCap
