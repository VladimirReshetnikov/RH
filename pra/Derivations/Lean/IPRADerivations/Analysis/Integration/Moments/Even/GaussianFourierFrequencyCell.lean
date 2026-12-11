import IPRADerivations.Core.EvalTactics
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierProductCell

/-! Varying the rational frequency at a fixed Gaussian node contributes
only the exact imaginary linear phase. This is the finite local step
for differentiating the Gaussian Fourier integral in frequency. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierFrequencyCell

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianCyclicExponentialSamples (sampleBound)
open GaussianEulerDecayIncrement (decay_observation_uniform_bound)
open GaussianFourierMomentCommonGrid (weight)
open GaussianFourierPhaseIncrement (phase original_phase_linear_increment)
open GaussianFourierProductCell (observation)
open GaussianNameRingLaws (three)
open GaussianFourierPhasePoint (point subst_point)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalHorner (qadd qmul positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qone)
open GaussianReciprocalHorner (qmul_associative)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Change the frequency from `k/b` to `(k+e)/b` at the actual
Gaussian node `A/B`. The derivative term is multiplication by
`±i eA/(bB)`, and the compact node bound `M` pays all quadratic
remainders on the same grid. -/
theorem original_frequency_increment (negative : Bool) (p R k e b A B c d M : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hb : Γ ⊢[PRAAx] le one b) (hA : Γ ⊢[PRAAx] le one A)
    (hB : Γ ⊢[PRAAx] le one B) (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (hM : Γ ⊢[PRAAx] le A M)
    (cap : Γ ⊢[PRAAx] le ((k+e)*A) (R*(b*B))) (small : Γ ⊢[PRAAx] le (e*A) (b*B)) :
    let H := b*B
    let S := sampleBound R
    let U := unit p
    Γ ⊢[PRAAx] distanceBounded (observation negative p R (k+e) b A B c d)
      (qmul (observation negative p R k b A B c d) (qadd qone (point negative (e*A) H)))
      (three*(S*((e*M)*(e*M))*U+(num 6*S+num 9)*(H*H))) (H*H*U) := by
  intro H S U
  let T := c*(A*A)
  let D := d*(B*B)
  let W := weight p A B c d
  let L := qadd qone (point negative (e*A) H)
  have hT : Γ ⊢[PRAAx] le one T := by ipra_pos with [hc, hA] using [T]
  have hD : Γ ⊢[PRAAx] le one D := by ipra_pos with [hd, hB] using [D]
  have hH := positive_product (Γ := Γ) b B hb hB
  have den := positive_product (Γ := Γ) _ _ (positive_product _ _ hH hH) (unit_positive p)
  have wBound := decay_observation_uniform_bound T D p hT hD
  have raw := original_phase_linear_increment negative p R (k*A) (e*A) H hR hH
    (le_congr (by ipra_ring) (.eqRefl _) cap) small
  have step : Γ ⊢[PRAAx] phase negative p R (k*A+e*A) H ≐ phase negative p R ((k+e)*A) H := by
    ipra_congr (phase negative (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl p, .eqRefl R, (by ipra_ring), .eqRefl H]
      using [phase, GaussianRadiusExponentialName.sample, GaussianRadiusExponentialName.subst_data, subst_point, subst_ap2]
  have align := GaussianRationalSyntheticDivision.qmul_congr (.eqRefl W) step
  have localNear := distance_congr align (qmul_associative W (phase negative p R (k*A) H) L).eqSymm
    (.eqRefl _) (.eqRefl _) (distance_mul_left_one den wBound raw)
  have bound := mul_le_mul_left e hM
  have enlarge := mul_le_mul_left three (add_le_add_right ((num 6*S+num 9)*(H*H))
    (mul_le_mul_right U (mul_le_mul_left S (Common.mul_le_mul bound bound))))
  exact distance_radius_mono_same den enlarge localNear

#print axioms original_frequency_increment

end LeanProofs.IPRA.Analysis.GaussianFourierFrequencyCell
