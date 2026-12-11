import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalMetric
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalValueBounds
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.RewriteTactics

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
  ipra_rcases le_total E F as hEF | hFE with [he, hf]
  · have h1 := mul_le_mul_left P (pw_le_pw w (by ipra_le! with [hEF] : (le E F :: Γ) ⊢[PRAAx] le (E+F) (two*F)))
    ipra_rw [pw_mul_bases two F w] at h1
    ipra_le! with [h1, hf]
  · have h1 := mul_le_mul_left P (pw_le_pw w (by ipra_le! with [hFE] : (le F E :: Γ) ⊢[PRAAx] le (E+F) (two*E)))
    ipra_rw [pw_mul_bases two E w] at h1
    ipra_le! with [h1, he]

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
    ipra_rw [pw_succ k j] at near
    exact positive_cancel hk (le_congr (by ipra_ring) (by ipra_ring) near)
  have hLeft : Γ ⊢[PRAAx] le (P*pw x w) B := by
    have h1 := mul_le_mul_left (L*pw a w) hpower
    have h2 := mul_le_mul_left (pw x w) (pw_le_pw j ceil)
    dsimp only [P, L, x, d, B] at h1 h2 ⊢
    ipra_rw [pw_mul_bases E a w, pw_mul_bases k b j] at h2
    ipra_rw [pw_mul_bases E a w, pw_mul_bases D a w]
    ipra_le! with [h1, h2]
  have hRight : Γ ⊢[PRAAx] le (P*pw y w) B := by
    let v := j+two
    have exp : Γ ⊢[PRAAx] w ≐ j+v := by
      dsimp only [w, t, v]
      ipra_ring
    dsimp only [B, P, L, y, d]
    ipra_rw [pw_mul_bases b D w, pw_mul_bases D a w, exp, pw_add a j v, pw_add b j v, ← exp]
    exact le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (pw a j*pw b j*pw D w) (pw_le_pw v ha))
  have sum := doubled_power_sum P x y B w hLeft hRight
  have norm := mul_le_mul_left P (pw_le_pw w interpolate)
  ipra_rw [pw_mul_bases R d w, pw_mul_bases Q (x+y) w] at norm
  have scaled := mul_le_mul_left (pw Q w) sum
  ipra_rw [pw_mul_bases two Q w]
  dsimp only [P, d] at norm
  have norm' : Γ ⊢[PRAAx] le (pw (D*a) w*(pw a j*pw R w)) (pw Q w*(pw a j*pw (x+y) w)) :=
    le_congr (by ipra_ring) (by ipra_ring) norm
  dsimp only [B, L, d] at scaled
  exact positive_cancel (pw_one_le (positive_product _ _ hD (le_trans hb ha)) w)
    (le_trans norm' (le_congr (.eqRefl _) (by ipra_ring) scaled))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderFractionalPowerEnvelope
