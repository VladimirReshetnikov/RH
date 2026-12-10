import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ContourJoinAgreement
import IPRADerivations.Core.CongruenceTactic

/-!
# The pole contradiction from one entry strictly inside the rectangle

`ContourJoinAgreement.contour_pole_contradiction_pointwise` takes the hypothesis `differ`: the two
lists `Ru`, `Rt` of Gaussian rationals have different numbers of entries in the closed rectangle
with real part between `L/S` and `2` and imaginary part between `−U/S` and `U/S` in the chart
anchored at `J` (`RetainedRectangleRootSelection.crossingCount`). This module derives `differ`,
and the side condition `L ≤ 2S`, from one entry of `Ru` strictly inside the rectangle and from
`crossingCount J S L U Rt = 0`.

* `bit_congr`: the crossing bit of equal points is equal.
* `count_positive_of_entry`: if the `k`-th entry of `R` (`k < length R`) has crossing bit one,
  then `1 ≤ crossingCount J S L U R` (a summand is at most the sum).
* `count_ne_of_entry`: if an entry of `Ru` equals a point `r` strictly inside the rectangle and
  `crossingCount J S L U Rt = 0`, then `crossingCount J S L U Ru ≠ crossingCount J S L U Rt`.
* `left_le_of_interior`: a point strictly inside the rectangle gives `L ≤ 2S`.
* `off_sides_of_strict`: if every entry of `R` with crossing bit one is strictly inside the
  rectangle, then `offSides J S L U R` (the crossing bit is `0` or `1`).
* `entry_pole_contradiction`: every formula is derivable from the hypotheses of
  `contour_pole_contradiction_pointwise` with `hL` and `differ` replaced by
  `live : k < length Ru`, `same : entry Ru k = r`, `inside : strictInterior J S L U r` and
  `none : crossingCount J S L U Rt = 0`.

Not proved (the remaining hypotheses of `entry_pole_contradiction`, all explicit arguments):
`1 ≤ S`, `U ≤ S · Rheight`, `1 ≤ F`, `1 ≤ T`; `offSides` and `capped` for both lists; the four cost
inequalities of the single-pole folds; the window table `Pw` with its length, its disk cap, the
bound of the base point, the two radius conditions and its payment; the pointwise agreement of
`Σ_u 1/(z − r) − Σ_t 1/(z − r)` with `Pw` at the nodes of the four sides; the perimeter payment and
the budget.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourCount

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalMetric (bounded)
open GaussianRationalL1 (rawDen raw_den_positive)
open GaussianCoefficientNameBounds (unit)
open FinitePolePilotChain (diskCap)
open RetainedHorizontalContourGeometry (centered rowCount)
open RetainedInteriorRootSquare (strictInterior realPositive realNegative)
open RetainedRectangleRootSelection (crossingBit crossingCount crossing_bit_cases subst_crossingBit)
open RetainedRotatedPoleTolerance (minDegree minMesh)
open RetainedExteriorPoleTolerance (perimeterBound)
open ContourCountRoots (offSides capped bit_of_strict)
open ContourJoinTwoLists (jointMesh leftOn widthOn heightOn)
open ContourJoinAgreement (pointwiseH pointwiseV contour_pole_contradiction_pointwise)
open scoped Fm

open private countBody countData count_body_at from
  IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedRectangleRootSelection

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The crossing bit of equal points is equal. -/
theorem bit_congr (J S L U : PTm n) {r r' : PTm n} (h : Γ ⊢[PRAAx] r ≐ r') :
    Γ ⊢[PRAAx] crossingBit J S L U r ≐ crossingBit J S L U r' := by
  ipra_congr (crossingBit (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5) with
    [.eqRefl J, .eqRefl S, .eqRefl L, .eqRefl U, h] using [subst_crossingBit]

/-- **One entry in the rectangle makes the count positive.** -/
theorem count_positive_of_entry (J S L U R k : PTm n) (live : Γ ⊢[PRAAx] lt k (length R))
    (hit : Γ ⊢[PRAAx] crossingBit J S L U (entry R k) ≐ one) :
    Γ ⊢[PRAAx] le one (crossingCount J S L U R) :=
  le_congr ((count_body_at J S L U R k).eqTrans hit) (.eqRefl _)
    (LeanProofs.IPRA.term_le_sum countBody (x := countData J S L U R) live)

/-- A list with an entry strictly inside the rectangle and a list with no entry in the closed
rectangle have different counts. -/
theorem count_ne_of_entry (J S L U Ru Rt k r : PTm n) (live : Γ ⊢[PRAAx] lt k (length Ru))
    (same : Γ ⊢[PRAAx] entry Ru k ≐ r) (inside : Γ ⊢[PRAAx] strictInterior J S L U r)
    (none : Γ ⊢[PRAAx] crossingCount J S L U Rt ≐ zero) :
    Γ ⊢[PRAAx] neg (crossingCount J S L U Ru ≐ crossingCount J S L U Rt) := by
  have pos : Γ ⊢[PRAAx] le one (crossingCount J S L U Ru) :=
    count_positive_of_entry J S L U Ru k live
      ((bit_congr J S L U same).eqTrans (bit_of_strict J S L U r inside))
  refine Prf.impI ?_
  have eq : (crossingCount J S L U Ru ≐ crossingCount J S L U Rt) :: Γ ⊢[PRAAx]
      crossingCount J S L U Ru ≐ zero := Prf.hyp0.eqTrans none.wk
  exact le_lt_absurd Fm.bot (le_congr (.eqRefl one) eq pos.wk) (Order.lt_succ_of_le (le_refl zero))

/-- A point strictly inside the rectangle: the left side is not to the right of the right side. -/
theorem left_le_of_interior (J S L U r : PTm n) (inside : Γ ⊢[PRAAx] strictInterior J S L U r) :
    Γ ⊢[PRAAx] le L (two*S) := by
  have a : Γ ⊢[PRAAx] le (S*realPositive J r) (S*(two*rawDen r+realNegative r)) :=
    mul_le_mul_left S (le_of_lt inside.andE₂.andE₁)
  have b : Γ ⊢[PRAAx] le (L*rawDen r+S*realNegative r) (S*(two*rawDen r+realNegative r)) :=
    le_trans (le_of_lt inside.andE₁) a
  have c : Γ ⊢[PRAAx] le (rawDen r*L+S*realNegative r) (rawDen r*(two*S)+S*realNegative r) :=
    le_congr (by ipra_ring) (by ipra_ring) b
  exact mul_le_cancel_at (Common.pos_of_one_le (raw_den_positive r)) (le_of_add_le_add_right c)

/-- If every entry in the closed rectangle is strictly inside it, no entry lies on a side line. -/
theorem off_sides_of_strict (J S L U R : PTm n)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (length (Syn.shift R)) ⟶
      ((crossingBit (Syn.shift J) (Syn.shift S) (Syn.shift L) (Syn.shift U)
          (entry (Syn.shift R) (var 0)) ≐ one) ⟶
        strictInterior (Syn.shift J) (Syn.shift S) (Syn.shift L) (Syn.shift U)
          (entry (Syn.shift R) (var 0))))) :
    Γ ⊢[PRAAx] offSides J S L U R := by
  refine .allI (.impI ?_)
  have strict := Prf.impE h.allOpen.wk Prf.hyp0
  exact (crossing_bit_cases (Syn.shift J) (Syn.shift S) (Syn.shift L) (Syn.shift U)
    (entry (Syn.shift R) (var 0))).orE (.orI₁ Prf.hyp0) (.orI₂ (.impE strict.wk Prf.hyp0))

/-- **The pole contradiction from one entry strictly inside the rectangle.** A list `Ru` with an
entry strictly inside the rectangle, a list `Rt` with no entry in the closed rectangle, and a
polynomial window germ `Pw` with `|(Σ_u 1/(z − r) − Σ_t 1/(z − r)) − Pw(z)| ≤ ε/D` at the nodes of
the contour, are contradictory when the errors are below `6`. -/
theorem entry_pole_contradiction
    (J S L U Rheight Ru Rt k r F H Q N t z T Pw d Ld M K e₂ ε D δ : PTm n) (φ : Fm PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hU : Γ ⊢[PRAAx] le U (S*Rheight))
    (hF : Γ ⊢[PRAAx] le one F) (hT : Γ ⊢[PRAAx] le one T)
    (live : Γ ⊢[PRAAx] lt k (length Ru)) (same : Γ ⊢[PRAAx] entry Ru k ≐ r)
    (inside : Γ ⊢[PRAAx] strictInterior J S L U r)
    (none : Γ ⊢[PRAAx] crossingCount J S L U Rt ≐ zero)
    (offU : Γ ⊢[PRAAx] offSides J S L U Ru) (offT : Γ ⊢[PRAAx] offSides J S L U Rt)
    (capsU : Γ ⊢[PRAAx] capped J S U Ru H Q) (capsT : Γ ⊢[PRAAx] capped J S U Rt H Q)
    (hN : Γ ⊢[PRAAx] le (minDegree H Q (perimeterBound Rheight) one T) N)
    (hM : Γ ⊢[PRAAx] le (minMesh N (perimeterBound Rheight) one T) F)
    (hm : Γ ⊢[PRAAx] le (num 36*T) F) (hp : Γ ⊢[PRAAx] le (num 30*T) (unit t))
    (hP : Γ ⊢[PRAAx] length Pw ≐ succ d) (hLd : Γ ⊢[PRAAx] le one Ld)
    (cap : Γ ⊢[PRAAx] diskCap Pw (two*Ld) one M one)
    (hc : Γ ⊢[PRAAx] bounded (centered J (leftOn (jointMesh F Ru Rt) L) (jointMesh F Ru Rt*S) zero
      (jointMesh F Ru Rt*U)) K (jointMesh F Ru Rt*S))
    (hhalf : Γ ⊢[PRAAx] le two (Ld*(jointMesh F Ru Rt*S)))
    (room : Γ ⊢[PRAAx] le (K+(widthOn (jointMesh F Ru Rt) S L+heightOn (jointMesh F Ru Rt) U))
      (Ld*(jointMesh F Ru Rt*S)))
    (pay : Γ ⊢[PRAAx] le
      ((heightOn (jointMesh F Ru Rt) U*(widthOn (jointMesh F Ru Rt) S L*(num 16*M)))*T)
      (e₂*((jointMesh F Ru Rt*S)*((Ld*(jointMesh F Ru Rt*S))*(Ld*(jointMesh F Ru Rt*S))))))
    (hD : Γ ⊢[PRAAx] le one D)
    (bottom : Γ ⊢[PRAAx] pointwiseH J (jointMesh F Ru Rt*S) (jointMesh F Ru Rt*U) Ru Rt Pw
      (leftOn (jointMesh F Ru Rt) L) zero (widthOn (jointMesh F Ru Rt) S L) ε D)
    (top : Γ ⊢[PRAAx] pointwiseH J (jointMesh F Ru Rt*S) (jointMesh F Ru Rt*U) Ru Rt Pw
      (leftOn (jointMesh F Ru Rt) L) (zero+heightOn (jointMesh F Ru Rt) U)
      (widthOn (jointMesh F Ru Rt) S L) ε D)
    (right : Γ ⊢[PRAAx] pointwiseV J (jointMesh F Ru Rt*S) (jointMesh F Ru Rt*U) Ru Rt Pw zero
      (leftOn (jointMesh F Ru Rt) L+widthOn (jointMesh F Ru Rt) S L)
      (heightOn (jointMesh F Ru Rt) U) ε D)
    (left : Γ ⊢[PRAAx] pointwiseV J (jointMesh F Ru Rt*S) (jointMesh F Ru Rt*U) Ru Rt Pw zero
      (leftOn (jointMesh F Ru Rt) L) (heightOn (jointMesh F Ru Rt) U) ε D)
    (perimeter : Γ ⊢[PRAAx] le ((ε*(two*(rowCount S L+two*U)))*T) (δ*(D*S)))
    (budget : Γ ⊢[PRAAx] lt (num 5*length Ru+num 5*length Rt+δ+e₂) (num 6*T)) :
    Γ ⊢[PRAAx] φ :=
  contour_pole_contradiction_pointwise J S L U Rheight Ru Rt F H Q N t z T Pw d Ld M K e₂ ε D δ φ hS
    (left_le_of_interior J S L U r inside) hU hF hT offU offT capsU capsT hN hM hm hp
    (count_ne_of_entry J S L U Ru Rt k r live same inside none) hP hLd cap hc hhalf room pay hD
    bottom top right left perimeter budget

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourCount
