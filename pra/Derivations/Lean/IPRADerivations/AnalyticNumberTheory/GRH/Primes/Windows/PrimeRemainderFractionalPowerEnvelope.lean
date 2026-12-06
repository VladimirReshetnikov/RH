import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalMetric
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalValueBounds

/-! A reciprocal-cutoff interpolation error preserves the near
power exponent and only doubles its leading coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 660000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderFractionalPowerEnvelope

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (positive_product)
open RationalValueBounds (positive_cancel)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem doubled_power_sum (P E F B w : PTm n)
    (he : Γ ⊢[PRAAx] le (P*pw E w) B) (hf : Γ ⊢[PRAAx] le (P*pw F w) B) :
    Γ ⊢[PRAAx] le (P*pw (E+F) w) (pw two w*B) := by
  refine .orE (le_total E F) ?_ ?_
  · let Δ := le E F :: Γ
    have pair : Δ ⊢[PRAAx] le (E+F) (two*F) :=
      le_congr (.eqRefl _) (by ipra_ring) (add_le_add_right F Prf.hyp0)
    exact (show Δ ⊢[PRAAx] le (P*pw (E+F) w) (pw two w*B) from
      le_trans (mul_le_mul_left P (pw_le_pw w pair))
        (le_congr ((congrMul (.eqRefl P) (pw_mul_bases two F w)).eqTrans (by ipra_ring)).eqSymm
          (.eqRefl _) (mul_le_mul_left (pw two w) hf.wk)))
  · let Δ := le F E :: Γ
    have pair : Δ ⊢[PRAAx] le (E+F) (two*E) :=
      le_congr (.eqRefl _) (by ipra_ring) (add_le_add_left E Prf.hyp0)
    exact (show Δ ⊢[PRAAx] le (P*pw (E+F) w) (pw two w*B) from
      le_trans (mul_le_mul_left P (pw_le_pw w pair))
        (le_congr ((congrMul (.eqRefl P) (pw_mul_bases two E w)).eqTrans (by ipra_ring)).eqSymm
          (.eqRefl _) (mul_le_mul_left (pw two w) he.wk)))

/-- For `y=a/b≥1` below the integer cutoff k, an upper bound of
`E/D+1/y` on the positive remainder `R/Q` transports the original
near power limit to `2*y^(-(t-1)/(2*t))`, where `t=succ j`.
The conclusion is given entirely by positive denominator clearing. -/
theorem interpolated_power_budget (a b k E D R Q j : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a)
    (hk : Γ ⊢[PRAAx] le one k) (hD : Γ ⊢[PRAAx] le one D)
    (ceil : Γ ⊢[PRAAx] le a (k*b)) :
    let t := succ j
    let w := two*t
    (Γ ⊢[PRAAx] le (pw k t*pw E w) (pw D w*k)) →
    (Γ ⊢[PRAAx] le (R*(D*a)) (Q*(E*a+b*D))) →
    (Γ ⊢[PRAAx] le (pw a j*pw R w) (pw b j*pw (two*Q) w)) := by
  intro t w near interpolate
  let P := pw a j
  let L := pw b j
  let d := D*a
  let x := E*a
  let y := b*D
  let B := L*pw d w
  have hpower : Γ ⊢[PRAAx] le (pw k j*pw E w) (pw D w) := by
    have left : Γ ⊢[PRAAx] pw k t*pw E w ≐ k*(pw k j*pw E w) :=
      (congrMul (pw_succ k j) (.eqRefl _)).eqTrans (by ipra_ring)
    exact positive_cancel hk (le_congr left (mul_comm _ _) near)
  have hLeft : Γ ⊢[PRAAx] le (P*pw x w) B := by
    have rearrange : Γ ⊢[PRAAx] pw (k*b) j*pw x w ≐ (L*pw a w)*(pw k j*pw E w) :=
      (congrMul (pw_mul_bases k b j) (pw_mul_bases E a w)).eqTrans (by dsimp only [L]; ipra_ring)
    have denominator : Γ ⊢[PRAAx] (L*pw a w)*pw D w ≐ B :=
      (by ipra_ring : Γ ⊢[PRAAx] (L*pw a w)*pw D w ≐ L*(pw D w*pw a w)).eqTrans
        (congrMul (.eqRefl _) (pw_mul_bases D a w).eqSymm)
    exact le_trans (mul_le_mul_right (pw x w) (pw_le_pw j ceil))
      (le_congr rearrange.eqSymm denominator (mul_le_mul_left (L*pw a w) hpower))
  have hRight : Γ ⊢[PRAAx] le (P*pw y w) B := by
    let v := j+two
    have exp : Γ ⊢[PRAAx] w ≐ j+v := by dsimp only [w,t,v]; ipra_ring
    have readA : Γ ⊢[PRAAx] pw a w ≐ P*pw a v :=
      (congrAp2 powF exp (.eqRefl a)).eqTrans (pw_add a j v)
    have readB : Γ ⊢[PRAAx] pw b w ≐ L*pw b v :=
      (congrAp2 powF exp (.eqRefl b)).eqTrans (pw_add b j v)
    have low : Γ ⊢[PRAAx] P*pw y w ≐ (P*L*pw D w)*pw b v :=
      (congrMul (.eqRefl _) ((pw_mul_bases b D w).eqTrans (congrMul readB (.eqRefl _)))).eqTrans (by ipra_ring)
    have high : Γ ⊢[PRAAx] B ≐ (P*L*pw D w)*pw a v :=
      (congrMul (.eqRefl L) ((pw_mul_bases D a w).eqTrans (congrMul (.eqRefl _) readA))).eqTrans (by ipra_ring)
    exact le_congr low.eqSymm high.eqSymm (mul_le_mul_left _ (pw_le_pw v ha))
  have sum := doubled_power_sum P x y B w hLeft hRight
  have norm : Γ ⊢[PRAAx] le (P*pw (R*d) w) (P*pw (Q*(x+y)) w) :=
    mul_le_mul_left P (pw_le_pw w interpolate)
  have left : Γ ⊢[PRAAx] P*pw (R*d) w ≐ pw d w*(P*pw R w) :=
    (congrMul (.eqRefl _) (pw_mul_bases R d w)).eqTrans (by ipra_ring)
  have middle : Γ ⊢[PRAAx] P*pw (Q*(x+y)) w ≐ pw Q w*(P*pw (x+y) w) :=
    (congrMul (.eqRefl _) (pw_mul_bases Q (x+y) w)).eqTrans (by ipra_ring)
  have right : Γ ⊢[PRAAx] pw Q w*(pw two w*B) ≐ pw d w*(L*pw (two*Q) w) :=
    (by unfold B; ipra_ring : Γ ⊢[PRAAx] pw Q w*(pw two w*B) ≐ pw d w*(L*(pw two w*pw Q w))).eqTrans
      (congrMul (.eqRefl _) (congrMul (.eqRefl _) (pw_mul_bases two Q w).eqSymm))
  have denominatorPositive : Γ ⊢[PRAAx] le one (pw d w) :=
    pw_one_le (positive_product _ _ hD (le_trans hb ha)) w
  exact positive_cancel denominatorPositive (le_trans (le_congr left middle norm)
    (le_congr (.eqRefl _) right (mul_le_mul_left (pw Q w) sum)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderFractionalPowerEnvelope
