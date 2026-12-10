import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourExclusion

/-!
# The rectangle to the right of the cut

The report rectangle `[X/S, 2] × [−U/S, U/S]` of `RHRootGuardExclusion` has its left side at
`X/S ≥ 1/4`, to the left of the critical line. The root of the exclusion context has real part
greater than `1/2 + 1/(16 T)` (`T = reportLT n₀`). This module cuts the rectangle at that abscissa:

  `[(8 T + 1)/(16 T), 2] × [−U/S, U/S]`,

written in the rectangle family of the count identity with the mesh denominator `16 T · S`, the
left numerator `(8 T + 1) · S` and the height numerator `16 T · U`.

* `cut_left`: `(8T + 1) · d < 16T · (x⁺ ∸ x⁻)` and `1 ≤ S` give
  `(8T + 1) S · d + 16T S · x⁻ < 16T S · x⁺`.
* `cut_interior`: a point strictly inside `[X/S, 2] × [−U/S, U/S]` with
  `(8T + 1) · d < 16T · rootAbscissa` is strictly inside the cut rectangle (`1 ≤ S`, `1 ≤ T`).
* `cut_rectangle_of`: together with `1 ≤ 16T · S` and `16T · U ≤ (16T · S) · Rheight` from
  `U ≤ S · Rheight`.
* `cut_rectangle`: in `rootContext Γ n₀ y q`, for `100 ≤ n₀` and `1 ≤ q` in `Γ`: with
  `S' = cutS n₀ y q`, `L' = cutL n₀ y q`, `U' = cutU n₀ y q`: `1 ≤ S'`, `U' ≤ S' · (J + 1)`, and the
  root of the context is strictly inside `[L'/S', 2] × [−U'/S', U'/S']`.

Not proved: that no entry of the principal root list lies on the left side `Re s = 1/2 + 1/(16 T)`
of the cut rectangle (`offSides` holds for the report rectangle, `RHContourExclusion`, and is not
known for the cut one).
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourCut

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (positive_product)
open GaussianRationalL1 (rawDen)
open OneSidedReportScaleTerms (reportJT reportLT)
open PrincipalTaylorPrescribedAgreement (report_length_paid)
open RetainedInteriorKernelCoordinates (rootAbscissa)
open RetainedInteriorRootSquare (strictInterior realPositive realNegative)
open RHRootGuardExclusion (rootContext root_interior)
open RHContourExclusion (anchorJ meshS heightU theRoot root_right of_outer rect_in_context)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The left side of the cut rectangle, cleared of denominators. -/
theorem cut_left (S T d xP xN : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (right : Γ ⊢[PRAAx] lt ((num 8*T+one)*d) ((num 16*T)*monus xP xN)) :
    Γ ⊢[PRAAx] lt (((num 8*T+one)*S)*d+((num 16*T)*S)*xN) (((num 16*T)*S)*xP) := by
  refine (le_total xN xP).orE ?_ ?_
  · have ex : le xN xP :: Γ ⊢[PRAAx] xP ≐ xN+monus xP xN := eq_add_of_le Prf.hyp0
    have s1 : le xN xP :: Γ ⊢[PRAAx] lt (S*((num 8*T+one)*d)) (S*((num 16*T)*monus xP xN)) :=
      Order.mul_lt_mul_left hS.wk right.wk
    have s2 : le xN xP :: Γ ⊢[PRAAx] le (succ (S*((num 8*T+one)*d))+((num 16*T)*S)*xN)
        (S*((num 16*T)*monus xP xN)+((num 16*T)*S)*xN) :=
      add_le_add_right (((num 16*T)*S)*xN) s1
    have rhs : le xN xP :: Γ ⊢[PRAAx] S*((num 16*T)*monus xP xN)+((num 16*T)*S)*xN ≐
        ((num 16*T)*S)*xP :=
      (by ipra_ring : le xN xP :: Γ ⊢[PRAAx] S*((num 16*T)*monus xP xN)+((num 16*T)*S)*xN ≐
        ((num 16*T)*S)*(xN+monus xP xN)).eqTrans (congrMul (.eqRefl _) ex.eqSymm)
    have lhs : le xN xP :: Γ ⊢[PRAAx] succ (S*((num 8*T+one)*d))+((num 16*T)*S)*xN ≐
        succ (((num 8*T+one)*S)*d+((num 16*T)*S)*xN) := by ipra_ring
    exact le_congr lhs rhs s2
  · have z : le xP xN :: Γ ⊢[PRAAx] monus xP xN ≐ zero := Prf.hyp0
    exact lt_zero_absurd _
      (lt_congr (.eqRefl _) ((congrMul (.eqRefl _) z).eqTrans (mul_zero _)) right.wk)

/-- **A point of the rectangle to the right of the cut is strictly inside the cut rectangle.** -/
theorem cut_interior (J S X U T r : PTm n) (hS : Γ ⊢[PRAAx] le one S) (hT : Γ ⊢[PRAAx] le one T)
    (inside : Γ ⊢[PRAAx] strictInterior J S X U r)
    (right : Γ ⊢[PRAAx] lt ((num 8*T+one)*rawDen r) ((num 16*T)*rootAbscissa J r)) :
    Γ ⊢[PRAAx] strictInterior J ((num 16*T)*S) ((num 8*T+one)*S) ((num 16*T)*U) r := by
  have hK : Γ ⊢[PRAAx] le one (num 16*T) := positive_product _ _ (Common.one_le_succ (num 15)) hT
  refine .andI (cut_left S T (rawDen r) (realPositive J r) (realNegative r) hS right)
    (.andI inside.andE₂.andE₁ (.andI ?_ ?_))
  · exact lt_congr (by ipra_ring) (by ipra_ring)
      (Order.mul_lt_mul_left hK inside.andE₂.andE₂.andE₁)
  · exact lt_congr (by ipra_ring) (by ipra_ring)
      (Order.mul_lt_mul_left hK inside.andE₂.andE₂.andE₂)

/-- The cut rectangle: its mesh denominator is positive, its height is bounded as before, and the
point is strictly inside. -/
theorem cut_rectangle_of (J S X U T Rheight r : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hT : Γ ⊢[PRAAx] le one T) (hU : Γ ⊢[PRAAx] le U (S*Rheight))
    (inside : Γ ⊢[PRAAx] strictInterior J S X U r)
    (right : Γ ⊢[PRAAx] lt ((num 8*T+one)*rawDen r) ((num 16*T)*rootAbscissa J r)) :
    Γ ⊢[PRAAx] le one ((num 16*T)*S) ⋏ (le ((num 16*T)*U) (((num 16*T)*S)*Rheight) ⋏
      strictInterior J ((num 16*T)*S) ((num 8*T+one)*S) ((num 16*T)*U) r) :=
  .andI (positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 15)) hT) hS)
    (.andI (le_congr (.eqRefl _) (mul_assoc _ _ _).eqSymm (mul_le_mul_left (num 16*T) hU))
      (cut_interior J S X U T r hS hT inside right))

/-! ### The cut rectangle in the exclusion context -/

/-- The mesh denominator of the cut rectangle. -/
abbrev cutS (n₀ y q : PTm n) : PTm (n+1) := (num 16*Syn.shift (reportLT n₀))*meshS n₀ y q

/-- The left numerator of the cut rectangle: its left side has real part `1/2 + 1/(16 T)`. -/
abbrev cutL (n₀ y q : PTm n) : PTm (n+1) := (num 8*Syn.shift (reportLT n₀)+one)*meshS n₀ y q

/-- The height numerator of the cut rectangle: the height of the report rectangle. -/
abbrev cutU (n₀ y q : PTm n) : PTm (n+1) := (num 16*Syn.shift (reportLT n₀))*heightU n₀ y q

/-- **The root of the exclusion context is strictly inside the cut rectangle.** -/
theorem cut_rectangle (n₀ y q : PTm n) (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀)
    (hq : Γ ⊢[PRAAx] le one q) :
    rootContext Γ n₀ y q ⊢[PRAAx] le one (cutS n₀ y q) ⋏
      (le (cutU n₀ y q) (cutS n₀ y q*succ (anchorJ y q)) ⋏
        strictInterior (anchorJ y q) (cutS n₀ y q) (cutL n₀ y q) (cutU n₀ y q)
          (theRoot n₀ y q)) := by
  have g := rect_in_context (Γ := Γ) n₀ y q hn₀ hq
  have hT : rootContext Γ n₀ y q ⊢[PRAAx] le one (Syn.shift (reportLT n₀)) :=
    of_outer n₀ y q (Order.shift_one_le
      (le_trans (Common.one_le_succ (num 7)) (report_length_paid n₀ hn₀)))
  exact cut_rectangle_of (anchorJ y q) (meshS n₀ y q) (Syn.shift (RHRootGuardExclusion.rectX n₀ y q))
    (heightU n₀ y q) (Syn.shift (reportLT n₀)) (succ (anchorJ y q)) (theRoot n₀ y q) g.andE₁ hT
    g.andE₂ (root_interior n₀ y q hn₀ hq) (root_right Γ n₀ y q)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourCut
