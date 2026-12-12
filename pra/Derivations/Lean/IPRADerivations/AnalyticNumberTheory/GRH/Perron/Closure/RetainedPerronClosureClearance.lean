import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Closure.RetainedPerronClosureCells

/-! Separation of both physical Perron poles from the literal refined
rectangular boundaries at height U/S₀. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronClosureClearance

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Probability.Variance (ad)
open GaussianRationalHorner (ofGaussian ofGaussian_represents)
open GaussianRationalLowerBounds (lower lower_congr lower_from_representation)
open GaussianRationalMetric (qsub)
open ComplexLogarithmRemainder (normSq normSq_code)
open RetainedPerronRationalWinding (chartDilation chartDenominator chartLeft chartPole chartPoleNumerator)
open RetainedPerronWindingGeometry (closingScale left_closing_pole_indices right_closing_pole_index
  right_closing_width)
open RetainedPerronAffinePoleRows (poleDisplacementNumerator chart_query_displacement)
open RetainedHorizontalContourGeometry (centered rowCount)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem ad_one_of_lt {a b : PTm n} (h : Γ ⊢[PRAAx] lt a b) :
    Γ ⊢[PRAAx] le one (ad a b) := by
  have diff : Γ ⊢[PRAAx] le (one+a) (monus b a+a) := by ipra_le! with [h, eq_add_of_le (le_of_lt h)]
  dsimp only [ad]
  ipra_le! with [le_of_add_le_add_right diff]

private theorem ad_one_of_reverse_lt {a b : PTm n} (h : Γ ⊢[PRAAx] lt b a) :
    Γ ⊢[PRAAx] le one (ad a b) :=
  le_congr (.eqRefl _) (add_comm _ _) (ad_one_of_lt h)

theorem chart_dilation_positive (M : PTm n) (left : Bool) (hM : Γ ⊢[PRAAx] le two M) :
    Γ ⊢[PRAAx] le one (chartDilation M left) := by
  cases left
  · exact (by ipra_pos [hM] : Γ ⊢[PRAAx] le one M)
  · exact (by ipra_pos [hM] : Γ ⊢[PRAAx] le one (M+two))

private theorem chart_width (M S₀ : PTm n) (left : Bool) (hM : Γ ⊢[PRAAx] le two M) :
    Γ ⊢[PRAAx] le (chartLeft M S₀) (two*chartDenominator M S₀ left) := by
  cases left
  · exact (by ipra_le! with [mul_le_mul_left S₀ (right_closing_width M hM)] :
      Γ ⊢[PRAAx] le (S₀*(M+two)) (two*(S₀*M)))
  · exact (by ipra_le! : Γ ⊢[PRAAx] le (S₀*closingScale M) (two*(S₀*closingScale M)))

/-- Bounds on the exact grid scale and horizontal extent for the
regular-polynomial quadrature on either affine chart. -/
theorem refined_chart_bounds (M S₀ U A H : PTm n) (left : Bool)
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) (hA : Γ ⊢[PRAAx] le one A)
    (hU : Γ ⊢[PRAAx] le U (S₀*H)) :
    let S := A*chartDenominator M S₀ left
    let L := A*chartLeft M S₀
    Γ ⊢[PRAAx] le one S ⋏ le L (two*S) ⋏ le S (num 4*L) ⋏ le (A*U) (S*H) := by
  intro S L
  have kd := chart_dilation_positive M left hM
  have qs : Γ ⊢[PRAAx] le one S := by ipra_pos [hA, hS₀, kd]
  have w : Γ ⊢[PRAAx] le L (two*S) := by ipra_le! with [chart_width M S₀ left hM] using [S, L]
  have sl : Γ ⊢[PRAAx] le S (num 4*L) := by
    cases left
    · exact (by ipra_le! : Γ ⊢[PRAAx] le (A*(S₀*M)) (num 4*(A*(S₀*(M+two)))))
    · exact (by ipra_le! : Γ ⊢[PRAAx] le (A*(S₀*closingScale M)) (num 4*(A*(S₀*closingScale M))))
  have ht : Γ ⊢[PRAAx] le (A*U) (S*H) := by ipra_le! with [hA, hU, kd] using [S, chartDenominator]
  exact .andI qs (.andI w (.andI sl ht))

private theorem pole_gap_lower (J M S₀ U A x j : PTm n) (left atZero : Bool)
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) (hA : Γ ⊢[PRAAx] le one A)
    (gap : Γ ⊢[PRAAx] le one (ad x (A*chartPoleNumerator M S₀ left atZero)) ⋎
      le one (ad j (A*U))) :
    let S := A*chartDenominator M S₀ left
    Γ ⊢[PRAAx] lower (qsub (centered J x S j (A*U)) (chartPole J M S₀ U left atZero)) one S := by
  let S := A*chartDenominator M S₀ left
  let G := poleDisplacementNumerator M S₀ U A x j left atZero
  let X := ad x (A*chartPoleNumerator M S₀ left atZero)
  let Y := ad j (A*U)
  have hS : Γ ⊢[PRAAx] le one (chartDenominator M S₀ left) := by
    ipra_pos [hS₀, chart_dilation_positive M left hM]
  have hQ : Γ ⊢[PRAAx] le one S := by ipra_pos [hA, hS]
  have norm : Γ ⊢[PRAAx] normSq G ≐ X*X+Y*Y := by
    have r := sq_nat (Γ := Γ) (⟨x,A*chartPoleNumerator M S₀ left atZero⟩ : ZT n)
    have i := sq_nat (Γ := Γ) (⟨j,A*U⟩ : ZT n)
    simp only [ZT.toZ_sq] at r i
    apply deriveNat
    dsimp only [G,poleDisplacementNumerator,X,Y]
    rw [normSq_code,r,i,Q.mk_add,map_add]
  have pos : Γ ⊢[PRAAx] le one (X*X+Y*Y) := by
    ipra_rcases gap as hx | hy
    · exact le_trans (Common.one_le_mul X X hx hx) (le_add_right _ _)
    · exact le_trans (Common.one_le_mul Y Y hy hy) (le_add_left _ _)
  have bound : Γ ⊢[PRAAx] lower (ofGaussian G S) one S :=
    lower_from_representation _ G S one S hQ hQ (ofGaussian_represents G S hQ)
      (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (S*S) (le_congr (.eqRefl _) norm.eqSymm pos)))
  exact lower_congr (chart_query_displacement J M S₀ U A x j left atZero hS hA).eqSymm
    (.eqRefl _) (.eqRefl _) bound

/-- No pole lies on either horizontal side of the literal selected
chart. Its distance is at least one unit of that chart mesh. -/
theorem horizontal_pole_clearance (J M S₀ U A x : PTm n) (left top atZero : Bool)
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀)
    (hU : Γ ⊢[PRAAx] le one U) (hA : Γ ⊢[PRAAx] le one A) :
    let S := A*chartDenominator M S₀ left
    let j := if top then zero+two*(A*U) else zero
    Γ ⊢[PRAAx] lower (qsub (centered J x S j (A*U)) (chartPole J M S₀ U left atZero)) one S := by
  let H := A*U
  have hH : Γ ⊢[PRAAx] le one H := by ipra_pos [hA, hU]
  apply pole_gap_lower J M S₀ U A x _ left atZero hM hS₀ hA
  apply Prf.orI₂
  cases top
  · exact ad_one_of_lt hH
  · exact ad_one_of_reverse_lt (a := zero+two*H) (b := H) (by ipra_le! with [hH])

/-- No pole lies on either vertical side of the literal selected
chart. Its distance is at least one unit of that chart mesh. -/
theorem vertical_pole_clearance (J M S₀ U A j : PTm n) (left right atZero : Bool)
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) (hA : Γ ⊢[PRAAx] le one A) :
    let S := A*chartDenominator M S₀ left
    let L := A*chartLeft M S₀
    let x := if right then L+rowCount S L else L
    Γ ⊢[PRAAx] lower (qsub (centered J x S j (A*U)) (chartPole J M S₀ U left atZero)) one S := by
  intro S L
  let X := A*chartPoleNumerator M S₀ left atZero
  have w : Γ ⊢[PRAAx] le L (two*S) := by ipra_le! with [chart_width M S₀ left hM] using [S, L]
  have end_eq : Γ ⊢[PRAAx] L+rowCount S L ≐ two*S := (eq_add_of_le w).eqSymm
  have noLeft : Γ ⊢[PRAAx] le one (ad L X) := by
    cases left
    · exact ad_one_of_reverse_lt (Order.mul_lt_mul_left hA
        (Order.mul_lt_mul_left hS₀ (right_closing_pole_index M atZero hM)))
    · exact ad_one_of_lt (Order.mul_lt_mul_left hA
        (Order.mul_lt_mul_left hS₀ (left_closing_pole_indices M atZero hM).andE₁))
  have extended : Γ ⊢[PRAAx] lt X (two*S) := by
    cases left
    · exact le_trans (Order.mul_lt_mul_left hA (Order.mul_lt_mul_left hS₀ (right_closing_pole_index M atZero hM))) w
    · have h := Order.mul_lt_mul_left hA (Order.mul_lt_mul_left hS₀ (left_closing_pole_indices M atZero hM).andE₂)
      exact lt_congr (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] A*(S₀*(two*closingScale M)) ≐ two*(A*(S₀*closingScale M))) h
  apply pole_gap_lower J M S₀ U A _ j left atZero hM hS₀ hA
  apply Prf.orI₁
  cases right
  · exact noLeft
  · exact ad_one_of_reverse_lt (show Γ ⊢[PRAAx] lt X (L+rowCount S L) by ipra_le! with [end_eq, extended])

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronClosureClearance
