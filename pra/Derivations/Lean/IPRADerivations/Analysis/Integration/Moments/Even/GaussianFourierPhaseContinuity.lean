import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierPhaseNorm

/-! Linear variation of the literal imaginary Fourier phase on a
subinterval of relative width at most one. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierPhaseContinuity

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianCyclicExponentialSamples (sampleBound)
open GaussianFourierPhaseIncrement (phase original_phase_linear_increment)
open GaussianFourierPhaseNorm (phase_bound_three)
open GaussianFourierPhasePoint (point point_bound)
open GaussianNameRingLaws (three)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalHorner (positive_product qadd qmul qmul_canonical)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalReciprocal (qone bounded_product_one_left bound_congr)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr qadd_sub_cancel)
open GaussianReciprocalHorner (qmul_one_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

/-- Dropping the linear model leaves a bound with one power of the
spatial step and a separate observation-clock error. -/
theorem phase_increment (negative : Bool) (p R A H B : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hB : Γ ⊢[PRAAx] le one B)
    (cap : Γ ⊢[PRAAx] le (A+H) (R*B)) (small : Γ ⊢[PRAAx] le H B) :
    let S := sampleBound R
    Γ ⊢[PRAAx] distanceBounded (phase negative p R (A+H) B) (phase negative p R A B)
      ((S+three)*H*unit p+(num 6*S+num 9)*B) (B*unit p) := by
  intro S
  let U := unit p
  let v := phase negative p R A B
  let w := point negative H B
  let L := qmul v (qadd qone w)
  have hU := unit_positive (Γ := Γ) p
  have hD := positive_product (Γ := Γ) B U hB hU
  have hD₂ := positive_product (Γ := Γ) (B*B) U (positive_product _ _ hB hB) hU
  have raw := original_phase_linear_increment negative p R A H B hR hB cap small
  have square := mul_le_mul_left H small
  have order : Γ ⊢[PRAAx] le ((S*(H*H)*U+(num 6*S+num 9)*(B*B))*(B*U))
      ((S*H*U+(num 6*S+num 9)*B)*(B*B*U)) := by
    ipra_le 𝔞 S*𝔞 B*𝔞 U*𝔞 U*sl square
  have first := distance_radius_mono _ _ _ _ _ _ hD₂ hD order raw
  have reference := phase_bound_three negative p R A B hR hB (le_trans (le_add_right A H) cap)
  have pointCap := point_bound negative H B H B hB hB (le_congr (mul_comm _ _) (.eqRefl _) (le_refl _))
  have product := bounded_product_one_left hB reference pointCap
  have dist : Γ ⊢[PRAAx] qsub L v ≐ qmul v w := by
    have canonical := GaussianRadiusExponentialName.sample_canonical (Γ := Γ) GaussianGammaCanonicalExponent.constantF R p
      (point negative A B)
    exact (qsub_congr ((qmul_add v qone w).eqTrans (qadd_congr (qmul_one_right v canonical) (.eqRefl _)))
      (.eqRefl v)).eqTrans (qadd_sub_cancel v _ (qmul_canonical _ _))
  have linear : Γ ⊢[PRAAx] distanceBounded L v (three*H) B := bound_congr dist.eqSymm (by unfold three; ipra_ring) (.eqRefl _) product
  have lifted : Γ ⊢[PRAAx] distanceBounded L v (three*H*U) (B*U) :=
    distance_radius_mono _ _ _ _ _ _ hB hD (le_of_eq_add (d := zero) (by ipra_ring)) linear
  exact distance_congr (.eqRefl _) (.eqRefl _) (by unfold U; ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hD first lifted)

#print axioms phase_increment

end LeanProofs.IPRA.Analysis.GaussianFourierPhaseContinuity
