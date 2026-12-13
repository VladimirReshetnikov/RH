import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WeightedContourChartPositions

/-!
# Real chart points left of the marked cut rectangle, and the pole `β = 1/2`

`WeightedContourRH.rh_of_reference_contour` takes the hypothesis `miss`: the chart point `rb` of the
exterior pole `s = β` of the reference model `Ψ(s) = K/(s − β) − (G(s)/s − κ)/(s − 1)` fails the
crossing test of the marked cut rectangle. In Landau's lemma of the reference proof
(`Lib/Analytic/Landau.lean`, `IsPolar.landau`) `β` is the real abscissa of the one-sided bound,
and for RH it is `β = 1/2`. This module proves `miss` for every real chart point to the left of
the rectangle, and in particular, unconditionally, for `β = 1/2` on the marked cut rectangle
(where `S' < 2L'` by `RHContourListsCut.marked_cut_left`).

* `realPoint J x b = centered J x b 0 0`: the chart point of the real number `s = x/b`.
* `real_point_coordinates`: `b·Re⁺ = x·D + b·Re⁻` for the raw real coordinates of
  `realPoint J x b` (`D` its raw denominator), when `1 ≤ b`.
* `real_point_outside`: `realPoint J x b` fails the crossing test of every rectangle with
  `S·x < L·b`, i.e. `x/b < L/S`.
* `half J = realPoint J 1 2` (`s = 1/2`); `marked_half_outside`: it fails the crossing test of the
  marked cut rectangle in `rootContext Γ n₀ y q` (`100 ≤ n₀`, `1 ≤ q`).
* `chart_miss_half`: the hypothesis `miss` of `rh_of_reference_contour` at `rb y = half (unitJ y)`.

The other hypotheses on `rb` (`hFG`, `hHb`, `hQb`, `hres`, …) and the node agreement with the model
of pole `β = 1/2` are not treated here.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WeightedContourChartHalf

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (represents ofGaussian_represents)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianDominantPairAlgebra (represents_cross)
open ComplexLogarithmRemainder (code eval_re_code)
open GaussianRootAlgebra (equal_re re_scale)
open RetainedHorizontalContourGeometry (centered)
open RetainedInteriorRootSquare (realPositive realNegative)
open RetainedRectangleRootSelection (crossingBit crossing_bit_iff crossing_bit_cases)
open QuarticTaylorCoefficientProgram (anchor)
open RHRootGuardExclusion (rootContext)
open RHContourExclusion (anchorJ)
open RHContourListsCut (markedS markedL markedU marked_cut_left)
open RHEndpointUnit (cutoff unitContext)
open RHEndpoint (cutoff_ge)
open RHContour (AtCutoffs unitJ)
open RHContourListsMarked (unitMarkS unitMarkL unitMarkU)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The chart point of the real number `s = x/b`. -/
abbrev realPoint (J x b : PTm n) : PTm n := centered J x b zero zero

/-- The chart point of `s = 1/2`. -/
abbrev half (J : PTm n) : PTm n := realPoint J one two

/-- `b·Re⁺ = x·D + b·Re⁻` at `realPoint J x b`, i.e. `Re s = x/b`. -/
theorem real_point_coordinates (J x b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] b*realPositive J (realPoint J x b) ≐
      x*rawDen (realPoint J x b)+b*realNegative (realPoint J x b) := by
  let r := realPoint J x b
  let A := code (⟨x,b*anchor J⟩ : ZT n) (⟨zero,zero⟩ : ZT n)
  have eq := represents_cross (Γ := Γ) r (rawGaussian r) A (rawDen r) b (raw_represents r)
    (ofGaussian_represents A b hb)
  have er := equal_re eq
  dsimp only [A] at er
  simp only [re_scale,eval_re_code] at er
  apply deriveNat
  dsimp only [realPositive,realNegative]
  simp only [ZT.toZ] at er
  ipra_simps
  linear_combination er

/-- A real chart point `s = x/b` left of the left side `L/S` fails the crossing test. -/
theorem real_point_outside (J S L U x b : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (h : Γ ⊢[PRAAx] lt (S*x) (L*b)) :
    Γ ⊢[PRAAx] crossingBit J S L U (realPoint J x b) ≐ zero := by
  let r := realPoint J x b
  have hD : Γ ⊢[PRAAx] le one (rawDen r) := raw_den_positive r
  have coS : Γ ⊢[PRAAx] S*(b*realPositive J r) ≐ S*(x*rawDen r+b*realNegative r) :=
    congrMul (.eqRefl S) (real_point_coordinates (Γ := Γ) J x b hb)
  refine .orE (crossing_bit_cases J S L U r) Prf.hyp0 ?_
  have hit := Prf.impE (crossing_bit_iff (Γ := Γ) J S L U r).andE₁.wk Prf.hyp0
  have hit' := mul_le_mul_left b hit.andE₁
  have hD' := BinderTactics.wkWith (crossingBit J S L U r ≐ one) hD
  have h' := BinderTactics.wkWith (crossingBit J S L U r ≐ one) h
  have coS' := natEq (BinderTactics.wkWith (crossingBit J S L U r ≐ one) coS)
  dsimp only [realPositive, realNegative] at coS'
  refine not_succ_le_self (S*x) _ ?_
  ipra_le sl hit' + sl h' * sl hD' + sl h' + sl hD' with -coS'

/-! ### The marked cut rectangle -/

section Marks

variable (n₀ y q : PTm n) (Ru Rt : PTm (n+1))

/-- `s = 1/2` fails the crossing test of the marked cut rectangle: `S' < 2L'`. -/
theorem marked_half_outside (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀) (hq : Γ ⊢[PRAAx] le one q) :
    rootContext Γ n₀ y q ⊢[PRAAx]
      crossingBit (anchorJ y q) (markedS n₀ y q Ru Rt) (markedL n₀ y q Ru Rt)
        (markedU n₀ y q Ru Rt) (half (anchorJ y q)) ≐ zero := by
  have h := (marked_cut_left (Γ := Γ) n₀ y q Ru Rt hn₀ hq).andE₁
  refine real_point_outside _ _ _ _ _ _ (by ipra_le 1) ?_
  ipra_le sl h

end Marks

/-- The hypothesis `miss` of `WeightedContourRH.rh_of_reference_contour` at
`rb y = half (unitJ y)`, the chart point of `β = 1/2`. -/
theorem chart_miss_half (Ru Rt : PTm 1 → PTm 2) :
    AtCutoffs fun y =>
      crossingBit (unitJ y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y) (unitMarkU Ru Rt y)
        (half (unitJ y)) ≐ zero := fun y _ =>
  marked_half_outside cutoff y one (Ru y) (Rt y) cutoff_ge (le_refl one)

#print axioms real_point_coordinates
#print axioms real_point_outside
#print axioms marked_half_outside
#print axioms chart_miss_half

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WeightedContourChartHalf
