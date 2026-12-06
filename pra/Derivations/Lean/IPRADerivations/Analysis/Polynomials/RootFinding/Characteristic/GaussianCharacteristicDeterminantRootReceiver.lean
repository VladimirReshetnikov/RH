import IPRADerivations.Analysis.Polynomials.RootFinding.Characteristic.GaussianCharacteristicDeterminantProduct

/-! # A determinant bound supplies bounds at the original root clock

A bound proved directly for the original matrix determinant also
bounds the actual computed characteristic-root products. The only
additional numerator charge is one dyadic unit at the requested clock.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianCharacteristicDeterminantRootReceiver

open_ipra
open GaussianCharacteristicDeterminantProduct (determinant_product rootProduct rootProductBounds tolerance)
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianRationalDistanceOrder (distance_radius_mono distance_symmetric norm_from_distance_same)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSlackRemoval (slack)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem root_product_with_slack (A m U V t : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hv : Γ ⊢[PRAAx] le one V) (hb : Γ ⊢[PRAAx] bounded (scalarDet A m) U V) :
    Γ ⊢[PRAAx] slack (rootProduct A m t) U V one t := by
  let X := scalarDet A m
  let P := rootProduct A m t
  let T := tolerance A m t
  let D := unit t
  have dt : Γ ⊢[PRAAx] le D T :=
    GaussianFactorBudget.power_monotone_length _ _ _ (le_succ_self one)
      (GaussianRootSchedule.precision_ge_index _ _ _ hm)
  have dp := unit_positive (Γ := Γ) t
  have tp : Γ ⊢[PRAAx] le one T := GaussianRootSchedule.tolerance_positive _ _ _
  have common := positive_product _ _ hv dp
  have closeness := distance_radius_mono P X one T V (V*D) tp common
    (le_congr (one_mul _).eqSymm (.eqRefl _) (mul_le_mul_left V dt))
    (distance_symmetric _ _ _ _ tp (determinant_product A m t hm))
  have cap := bounded_radius_mono X U V (U*D) (V*D) hv common (le_of_eq_add (d := zero) (by ipra_ring)) hb
  change Γ ⊢[PRAAx] bounded P (U*D+one*V) (V*D)
  exact bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _) (norm_from_distance_same common closeness cap)

/-- A bound for the actual determinant can enter the existing
root-product height comparison at the original characteristic clocks. -/
theorem root_product_bounds_of_determinant (A m U V : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hv : Γ ⊢[PRAAx] le one V) (hb : Γ ⊢[PRAAx] bounded (scalarDet A m) U V) :
    Γ ⊢[PRAAx] rootProductBounds A m U V one := by
  refine .allI ?_
  let Δ := Γ.map Fm.shift
  let A₁ := Syn.shift A
  let m₁ := Syn.shift m
  let U₁ := Syn.shift U
  let V₁ := Syn.shift V
  have b : Δ ⊢[PRAAx] bounded (scalarDet A₁ m₁) U₁ V₁ := by
    simpa only [Δ, A₁, m₁, U₁, V₁, Fm.shift, Syn.shift, GaussianRationalMetric.subst_bounded, subst_scalarDet] using hb.shift
  simpa only [Δ, A₁, m₁, U₁, V₁, Syn.shift, PTm.subst_succ, PTm.subst_zero] using
    root_product_with_slack A₁ m₁ U₁ V₁ (var 0) (Order.shift_one_le hm) (Order.shift_one_le hv) b

end LeanProofs.IPRA.Analysis.GaussianCharacteristicDeterminantRootReceiver
