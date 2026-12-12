import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Closure.RetainedPerronOuterSideSum

/-! A common height and width choice for the scalar Perron tails. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronOuterSidePayment

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open RetainedPerronOuterSideGeometry (farAbscissa far_abscissa_positive)
open RetainedPerronWindingGeometry (right_closing_width)
open RetainedPerronOuterSideSum (horizontalNumeratorCap verticalNumeratorCap
  horizontalNumeratorCapWithDenominator verticalNumeratorCapWithDenominator closure_other_sides_bound_with_denominator)
open RetainedPerronClosureEdgeWindow (closureOtherSides)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem near_height_cubic (P U : PTm n)
    (lower : Γ ⊢[PRAAx] le P U) (upper : Γ ⊢[PRAAx] le (two*U) (num 3*P)) :
    Γ ⊢[PRAAx] le (P*(P*P)+U*(U*U)) (two*P*(U*U)) := by
  let w := monus U P
  have u : Γ ⊢[PRAAx] U ≐ P+w := eq_add_of_le lower
  let d := monus P (two*w)
  let Q := two*w+d
  let V := Q+w
  have p : Γ ⊢[PRAAx] P ≐ Q := eq_add_of_le
    (le_of_add_le_add_right (by ipra_le! with [upper, u] : Γ ⊢[PRAAx] le (two*w+two*P) (P+two*P)))
  have v : Γ ⊢[PRAAx] U ≐ V := u.eqTrans (congrAdd p (.eqRefl w))
  exact le_congr (congrAdd (congrMul p (congrMul p p)) (congrMul v (congrMul v v))).eqSymm
    (congrMul (congrMul (.eqRefl two) p) (congrMul v v)).eqSymm (by ipra_le! using [Q, V])

/-- The original three outer sides retain the same bound at a rational
height between M and M+1, on either closing chart and any refinement. -/
theorem outer_sides_marked_height_bound (C J M S₀ U A B N : PTm n) (left : Bool)
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) (hA : Γ ⊢[PRAAx] le one A)
    (hN : Γ ⊢[PRAAx] le one N)
    (lower : Γ ⊢[PRAAx] le (S₀*M) U) (upper : Γ ⊢[PRAAx] le U (S₀*succ M))
    (bot : Γ ⊢[PRAAx] horizontalNumeratorCapWithDenominator C M S₀ U A B N left false)
    (top : Γ ⊢[PRAAx] horizontalNumeratorCapWithDenominator C M S₀ U A B N left true)
    (far : Γ ⊢[PRAAx] verticalNumeratorCapWithDenominator C M S₀ U A B N left) :
    Γ ⊢[PRAAx] distanceBounded (closureOtherSides C M S₀ U A left) qzero (num 8*B) (M*N) := by
  let P := S₀*M
  let R := farAbscissa M left false
  let D := U*U
  let E := S₀*(M*R)
  let H := (M+two)*B*(S₀*S₀)
  let V := (two*U)*B
  have hp : Γ ⊢[PRAAx] le one P := by ipra_pos with [hS₀, hM] using [P]
  have hu := le_trans hp lower
  have hr := far_abscissa_positive M left false hM
  have bwidth := right_closing_width M hM
  have far_width : Γ ⊢[PRAAx] le M (two*R) := by
    cases left
    · change Γ ⊢[PRAAx] le M (two*succ M)
      ipra_le!
    · change Γ ⊢[PRAAx] le M (two*pred M)
      have hr' : Γ ⊢[PRAAx] le one (pred M) := hr
      ipra_le! with [Common.pos_of_two_le hM, hr']
  have range : Γ ⊢[PRAAx] le (two*U) (num 3*P) := by ipra_le! with [hM, upper] using [P]
  have hor : Γ ⊢[PRAAx] le (H*M) (two*B*(P*P)) := by ipra_le! with [bwidth] using [H, P]
  have ver : Γ ⊢[PRAAx] le (V*M*P) (num 4*B*E*U) := by ipra_le! with [far_width] using [V, E, P]
  have cost : Γ ⊢[PRAAx] le ((two*H*E+V*D)*M) ((num 8*B)*(D*E)) :=
    Common.mul_cancel_le hp (by
      ipra_le! with [hor, ver, near_height_cubic P U lower range] using [P, D, E, H, V])
  have paid : Γ ⊢[PRAAx] le ((two*H*E+V*D)*(M*N)) ((num 8*B)*((D*E)*N)) := by ipra_le! with [cost]
  exact distance_radius_mono _ _ _ _ _ _
    (by ipra_pos with [hu, hS₀, hM, hr, hN] using [D, E]) (by ipra_pos with [hM, hN]) paid
    (closure_other_sides_bound_with_denominator C J M S₀ U A B N left hM hS₀ hu hA hN bot top far)

/-- At the original equal-height choice this keeps the same side payment. -/
theorem outer_sides_equal_height_bound_with_denominator (C J M S₀ A B N : PTm n) (left : Bool)
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) (hA : Γ ⊢[PRAAx] le one A)
    (hN : Γ ⊢[PRAAx] le one N)
    (bot : Γ ⊢[PRAAx] horizontalNumeratorCapWithDenominator C M S₀ (S₀*M) A B N left false)
    (top : Γ ⊢[PRAAx] horizontalNumeratorCapWithDenominator C M S₀ (S₀*M) A B N left true)
    (far : Γ ⊢[PRAAx] verticalNumeratorCapWithDenominator C M S₀ (S₀*M) A B N left) :
    Γ ⊢[PRAAx] distanceBounded (closureOtherSides C M S₀ (S₀*M) A left) qzero (num 8*B) (M*N) :=
  outer_sides_marked_height_bound C J M S₀ (S₀*M) A B N left hM hS₀ hA hN
    (le_refl _) (mul_le_mul_left S₀ (le_succ_self M)) bot top far

theorem outer_sides_equal_height_bound (C J M S₀ A B : PTm n) (left : Bool)
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) (hA : Γ ⊢[PRAAx] le one A)
    (bot : Γ ⊢[PRAAx] horizontalNumeratorCap C M S₀ (S₀*M) A B left false)
    (top : Γ ⊢[PRAAx] horizontalNumeratorCap C M S₀ (S₀*M) A B left true)
    (far : Γ ⊢[PRAAx] verticalNumeratorCap C M S₀ (S₀*M) A B left) :
    Γ ⊢[PRAAx] distanceBounded (closureOtherSides C M S₀ (S₀*M) A left) qzero (num 8*B) M :=
  distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (Common.mul_one_right _)
    (outer_sides_equal_height_bound_with_denominator C J M S₀ A B one left hM hS₀ hA (le_refl one) bot top far)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronOuterSidePayment
