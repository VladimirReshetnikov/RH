import IPRADerivations.Analysis.Euler.Integration.Decay.Increments.GaussianEulerDecaySharedDenominator

/-! Rational argument perturbations of the actual Gaussian decay
sampler, on arbitrary positive denominators. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianEulerDecayRationalComparison

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerDecayMesh (observation subst_observation observation_rescale observation_numerator_congr)
open GaussianEulerDecaySharedDenominator (shared_denominator_global_increment)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

private theorem ordered_comparison (p A C E L M : PTm n)
    (hE : Γ ⊢[PRAAx] le one E) (hM : Γ ⊢[PRAAx] le one M)
    (order : Γ ⊢[PRAAx] le A C) (cross : Γ ⊢[PRAAx] le (M*C) (M*A+L*E)) :
    Γ ⊢[PRAAx] distanceBounded (observation C E p) (observation A E p)
      (num 8*L*unit p+num 14*M) (M*unit p) := by
  let H := monus C A
  let U := unit p
  have shape : Γ ⊢[PRAAx] C ≐ A+H := eq_add_of_le order
  have hU := unit_positive (Γ := Γ) p
  have gap : Γ ⊢[PRAAx] le (M*H) (L*E) := by
    have e := natEq shape
    ipra_le sl cross using linear_combination 𝔞 M*e
  have pay : Γ ⊢[PRAAx] le ((num 8*H*U+num 14*E)*(M*U)) ((num 8*L*U+num 14*M)*(E*U)) := by
    ipra_le 8*(𝔞 U)^2*sl gap
  exact distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hE hU) (positive_product _ _ hM hU) pay
    (distance_congr (observation_numerator_congr (A+H) C E p shape.eqSymm) (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (shared_denominator_global_increment p A H E hE))

/-- Cross-multiplied rational argument gaps control the difference of
the two literal decay samples at a common precision. -/
theorem observation_comparison (p A B C D L M : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D) (hM : Γ ⊢[PRAAx] le one M)
    (left : Γ ⊢[PRAAx] le (M*(A*D)) (M*(C*B)+L*B*D))
    (right : Γ ⊢[PRAAx] le (M*(C*B)) (M*(A*D)+L*B*D)) :
    Γ ⊢[PRAAx] distanceBounded (observation A B p) (observation C D p)
      (num 8*L*unit p+num 14*M) (M*unit p) := by
  let a := A*D
  let b := C*B
  let E := B*D
  have hE := positive_product (Γ := Γ) B D hB hD
  have hU := unit_positive (Γ := Γ) p
  have aRead : Γ ⊢[PRAAx] observation a E p ≐ observation A B p := observation_rescale A B D p hB hD
  have bRead : Γ ⊢[PRAAx] observation b E p ≐ observation C D p := by
    have eq : Γ ⊢[PRAAx] observation b E p ≐ observation b (D*B) p := by
      ipra_congr (observation (var 0) (var 1) (var 2) : PTm 3)
        with [.eqRefl b, mul_comm B D, .eqRefl p] using [subst_observation]
    exact eq.eqTrans (observation_rescale C D B p hD hB)
  have lg : Γ ⊢[PRAAx] le (M*a) (M*b+L*E) :=
    le_congr (.eqRefl _) (by unfold E b; ipra_ring) left
  have rg : Γ ⊢[PRAAx] le (M*b) (M*a+L*E) :=
    le_congr (.eqRefl _) (by unfold E a; ipra_ring) right
  have choose := le_total (Γ := Γ) a b
  ipra_rcases choose as first | second with [hE, hU, hM, aRead, bRead, lg, rg]
  · exact distance_congr aRead bRead (.eqRefl _) (.eqRefl _)
      (distance_symmetric _ _ _ _ (positive_product _ _ hM hU) (ordered_comparison p a b E L M hE hM first rg))
  · exact distance_congr aRead bRead (.eqRefl _) (.eqRefl _)
      (ordered_comparison p b a E L M hE hM second lg)

#print axioms observation_comparison

end LeanProofs.IPRA.Analysis.GaussianEulerDecayRationalComparison
