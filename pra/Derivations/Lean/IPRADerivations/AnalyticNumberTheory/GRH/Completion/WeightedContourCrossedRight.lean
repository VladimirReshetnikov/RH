import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WeightedContourRH
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.PrincipalScheduledRootResidual

/-!
# Only crossed entries need to avoid the right side `Re s = 2`

The contour test of `WeightedContourRH.rh_of_reference_contour` asks, at both cutoffs, for
`offRight J Ru` and `offRight J Rt`: *no* entry of the two lists has real part exactly `2`
(`SideMarksOffSides`). For the list of roots of the principal Taylor split this is a statement
about every entry, including entries far above the height where the Taylor approximation is
controlled; it is not proved anywhere and it need not hold. The marked rectangle only needs it for
entries that the closed rectangle actually meets.

* `crossedRight J S L U R`: every entry `r` of `R` with `crossingBit J S L U r = 1` (in the closed
  rectangle `[L/S, 2] × [−U/S, U/S]`) has real part different from `2`. It follows from
  `offRight J R` (`crossed_of_off_right`), holds for a list with crossing count zero
  (`crossed_of_count_zero`), and is closed under concatenation (`crossed_append`).
* `off_sides_of_crossed_mark`, `marked_off_sides_crossed`: the side marks of `SideMarksLines` keep
  every entry off the sides of the marked rectangle under `crossedRight` alone
  (`SideMarksLines.marked_entry_off_sides` already takes the conditional form).
* `marked_cut_rectangle_crossed`: `RHContourListsCut.marked_cut_rectangle` with `offRight` replaced
  by `crossedRight` at the marked cut rectangle.
* `principal_crossed`: **for the principal root list `crossedRight` holds unconditionally** on every
  rectangle of half-height at most `H ≤ J + 8`, by the exact right-edge separation
  `PrincipalRightCrossingSeparation.crossed_root_right_ne` (the Taylor product is bounded below on
  the right strip, so a crossed root cannot sit on `Re s = 2`). The marked cut rectangle has
  half-height at most `J + 2` (`RHContourListsMarks.marked_rectangle`), so
  `unit_principal_crossed` gives it in the root context at the cutoffs, for any second list.
* `rh_of_reference_contour_crossed`: `WeightedContourRH.rh_of_reference_contour` with `rightU`,
  `rightT` weakened to `unitCrossed Ru Rt Ru`, `unitCrossed Ru Rt Rt` (the `crossedRight`
  conditions at the marked cut rectangle).

No hypothesis is added; `crossedRight` is weaker than `offRight`, so every use of the old theorem
is a use of the new one.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WeightedContourCrossedRight

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length append subst_append subst_length)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (reciprocal qone)
open GaussianRationalL1 (rawDen)
open GaussianRationalSyntheticDivision (canonical_coefficient_at)
open GaussianCoefficientNameBounds (unit)
open FinitePolePilotChain (diskCap)
open RetainedHorizontalContourGeometry (point centered rowCount)
open RetainedInteriorRootSquare (strictInterior realPositive realNegative)
open RetainedRectangleRootSelection (crossingBit crossingCount)
open RetainedPoleStripGeometry (cap)
open RetainedRotatedPoleTolerance (minDegree minMesh)
open RetainedExteriorPoleTolerance (perimeterBound)
open RetainedPrincipalLeftBinMark (principalRoots subst_principalRoots)
open PrincipalRightCrossingSeparation (crossed_root_right_ne)
open PrincipalScheduledRootResidual (principal_roots_canonical)
open PrincipalTaylorPrescribedAgreement (report_length_paid)
open OneSidedReportScaleTerms (reportJT reportLT)
open ContourCountRoots (offSides capped)
open ContourJoinNonvanishing (subst_offSides)
open ContourJoinTwoLists (leftOn widthOn heightOn)
open SideMarksLines (leftSide heightSide subst_leftSide subst_heightSide marked_entry_off_sides)
open SideMarksOffSides (offRight)
open RHContourListsAppend (row_append off_right_at off_right_shift off_sides_of_append)
open RHContourListsMarks (fine markS markL markU marked_rectangle)
open RHContourCut (cutS cutL cutU cut_rectangle)
open RHContourListsCut (markedS markedL markedU cut_left_positive)
open RHRootGuardExclusion (rootContext roots RootExclusion rh_of_root_exclusion)
open RHContourExclusion (anchorJ theRoot rootList of_outer)
open RHEndpointUnit (cutoff unitContext)
open RHEndpoint (cutoff_ge)
open RHContourCount (count_ne_of_entry count_positive_of_entry)
open RHContour (IsCutoff AtCutoffs unitJ unitRoot unitRoots mesh)
open RHContourListsMarked (unitMarkS unitMarkL unitMarkU)
open WeightedContourTables (chartPoint chartOne weightTable polyTable)
open WeightedContourNode (residue)
open WeightedContourSides (chartAgreeH chartAgreeV)
open WeightedContourContradiction (reference_contour_contradiction)
open scoped Fm

open private countData from
  IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedRectangleRootSelection

section Crossed

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Every entry of `R` in the closed rectangle `[L/S, 2] × [−U/S, U/S]` has real part different
from `2`. -/
def crossedRight (J S L U R : PTm n) : Fm PTm n :=
  .all (lt (var 0) (length (Syn.shift R)) ⟶
    ((crossingBit (Syn.shift J) (Syn.shift S) (Syn.shift L) (Syn.shift U)
        (entry (Syn.shift R) (var 0)) ≐ one) ⟶
      neg (realPositive (Syn.shift J) (entry (Syn.shift R) (var 0)) ≐
        two*rawDen (entry (Syn.shift R) (var 0))+realNegative (entry (Syn.shift R) (var 0)))))

ipra_subst crossedRight [neg, one, two, Syn.subst_shift, Syn.shift_subst]

/-- `crossedRight` at an index term. -/
theorem crossed_at (J S L U R k : PTm n) (h : Γ ⊢[PRAAx] crossedRight J S L U R) :
    Γ ⊢[PRAAx] lt k (length R) ⟶ ((crossingBit J S L U (entry R k) ≐ one) ⟶
      neg (realPositive J (entry R k) ≐ two*rawDen (entry R k)+realNegative (entry R k))) := by
  ipra_elim h at k using [crossedRight, neg, one, two]

/-- `crossedRight` under one more variable. -/
theorem crossed_shift (J S L U R : PTm n) (h : Γ ⊢[PRAAx] crossedRight J S L U R) :
    Γ.map Fm.shift ⊢[PRAAx]
      crossedRight (Syn.shift J) (Syn.shift S) (Syn.shift L) (Syn.shift U) (Syn.shift R) := by
  simpa only [Syn.shift, Fm.shift, subst_crossedRight] using h.shift

/-- **`offRight` implies `crossedRight` for every rectangle.** -/
theorem crossed_of_off_right (J S L U R : PTm n) (h : Γ ⊢[PRAAx] offRight J R) :
    Γ ⊢[PRAAx] crossedRight J S L U R := by
  unfold crossedRight
  exact .allI (.impI (.impI
    ((off_right_at _ _ (var 0) (off_right_shift J R h)).wk.wk.impE Prf.hyp1)))

ipra_subst crossingCount [countData, subst_length]

/-- **A list with no entry in the closed rectangle satisfies the condition vacuously.** If
`crossingCount J S L U R = 0`, no entry has crossing bit one (a summand is at most the sum,
`RHContourCount.count_positive_of_entry`). -/
theorem crossed_of_count_zero (J S L U R : PTm n)
    (none : Γ ⊢[PRAAx] crossingCount J S L U R ≐ zero) :
    Γ ⊢[PRAAx] crossedRight J S L U R := by
  unfold crossedRight
  have z : Γ.map Fm.shift ⊢[PRAAx] crossingCount (Syn.shift J) (Syn.shift S) (Syn.shift L)
      (Syn.shift U) (Syn.shift R) ≐ zero := by
    simpa only [Syn.shift, subst_crossingCount, PTm.subst_zero] using Order.shift_eq none
  refine .allI (.impI (.impI ?_))
  exact le_lt_absurd _
    (le_congr (.eqRefl one) z.wk.wk
      (count_positive_of_entry _ _ _ _ _ (var 0) Prf.hyp1 Prf.hyp0))
    (Order.lt_succ_of_le (le_refl zero))

/-- The condition on one point respects equality of points. -/
theorem crossed_row_congr (J S L U : PTm n) (Δ : List (Fm PTm n)) (r r' : PTm n)
    (e : Δ ⊢[PRAAx] r ≐ r')
    (h : Δ ⊢[PRAAx] (crossingBit J S L U r ≐ one) ⟶
      neg (realPositive J r ≐ two*rawDen r+realNegative r)) :
    Δ ⊢[PRAAx] (crossingBit J S L U r' ≐ one) ⟶
      neg (realPositive J r' ≐ two*rawDen r'+realNegative r') := by
  ipra_eqSubst ((crossingBit (Syn.shift J) (Syn.shift S) (Syn.shift L) (Syn.shift U) (var 0) ≐ one) ⟶
    neg (realPositive (Syn.shift J) (var 0) ≐ two*rawDen (var 0)+realNegative (var 0)))
    using e, h [neg, one, two]

/-- **`crossedRight` for a concatenation from `crossedRight` for the two parts.** -/
theorem crossed_append (J S L U R R' : PTm n) (h : Γ ⊢[PRAAx] crossedRight J S L U R)
    (h' : Γ ⊢[PRAAx] crossedRight J S L U R') :
    Γ ⊢[PRAAx] crossedRight J S L U (append R R') := by
  have a := crossed_shift _ _ _ _ _ h
  have b := crossed_shift _ _ _ _ _ h'
  unfold crossedRight
  rw [show Syn.shift (append R R') = append (Syn.shift R) (Syn.shift R') from subst_append _ R R']
  exact .allI (.impI (row_append
    (fun r => (crossingBit (Syn.shift J) (Syn.shift S) (Syn.shift L) (Syn.shift U) r ≐ one) ⟶
      neg (realPositive (Syn.shift J) r ≐ two*rawDen r+realNegative r))
    (crossed_row_congr _ _ _ _) (Syn.shift R) (Syn.shift R') (var 0)
    (fun j => (crossed_at _ _ _ _ _ j a).wk) (fun j => (crossed_at _ _ _ _ _ j b).wk) Prf.hyp0))

/-! ### The side marks under `crossedRight` -/

/-- No entry of the list lies on a side of the rectangle with the selected left abscissa and
half-height, if no entry in the closed rectangle has real part exactly `2`. -/
theorem off_sides_of_crossed_mark (J S L U R : PTm n)
    (right : Γ ⊢[PRAAx] crossedRight J S (leftSide J S L R) (heightSide S U R) R) :
    Γ ⊢[PRAAx] offSides J S (leftSide J S L R) (heightSide S U R) R := by
  have a := crossed_shift _ _ _ _ _ right
  rw [show Syn.shift (leftSide J S L R) =
      leftSide (Syn.shift J) (Syn.shift S) (Syn.shift L) (Syn.shift R) from subst_leftSide _ J S L R,
    show Syn.shift (heightSide S U R) =
      heightSide (Syn.shift S) (Syn.shift U) (Syn.shift R) from subst_heightSide _ S U R] at a
  unfold offSides
  rw [show Syn.shift (leftSide J S L R) =
      leftSide (Syn.shift J) (Syn.shift S) (Syn.shift L) (Syn.shift R) from subst_leftSide _ J S L R,
    show Syn.shift (heightSide S U R) =
      heightSide (Syn.shift S) (Syn.shift U) (Syn.shift R) from subst_heightSide _ S U R]
  exact .allI (.impI (marked_entry_off_sides _ _ _ _ _ (var 0) Prf.hyp0
    ((crossed_at _ _ _ _ _ (var 0) a).wk.impE Prf.hyp0)))

/-- **No entry of the list lies on a side of the marked rectangle**, if no entry in the closed
marked rectangle has real part exactly `2`. -/
theorem marked_off_sides_crossed (J S L U R : PTm n)
    (right : Γ ⊢[PRAAx] crossedRight J (markS S R) (markL J S L R) (markU S U R) R) :
    Γ ⊢[PRAAx] offSides J (markS S R) (markL J S L R) (markU S U R) R :=
  off_sides_of_crossed_mark J (S*fine R) (monus (L*fine R) (succ (length R))) (U*fine R) R right

/-- **The marked cut rectangle** (`RHContourListsCut.marked_cut_rectangle`) with `offRight`
replaced by `crossedRight` at the marked cut rectangle. -/
theorem marked_cut_rectangle_crossed (n₀ y q : PTm n) (Ru Rt : PTm (n+1))
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀) (hq : Γ ⊢[PRAAx] le one q)
    (rightU : rootContext Γ n₀ y q ⊢[PRAAx] crossedRight (anchorJ y q) (markedS n₀ y q Ru Rt)
      (markedL n₀ y q Ru Rt) (markedU n₀ y q Ru Rt) Ru)
    (rightT : rootContext Γ n₀ y q ⊢[PRAAx] crossedRight (anchorJ y q) (markedS n₀ y q Ru Rt)
      (markedL n₀ y q Ru Rt) (markedU n₀ y q Ru Rt) Rt) :
    rootContext Γ n₀ y q ⊢[PRAAx] le one (markedS n₀ y q Ru Rt) ⋏
      (le (markedL n₀ y q Ru Rt) (two*markedS n₀ y q Ru Rt) ⋏
        (le (markedU n₀ y q Ru Rt) (markedS n₀ y q Ru Rt*succ (succ (anchorJ y q))) ⋏
          (strictInterior (anchorJ y q) (markedS n₀ y q Ru Rt) (markedL n₀ y q Ru Rt)
              (markedU n₀ y q Ru Rt) (theRoot n₀ y q) ⋏
            (offSides (anchorJ y q) (markedS n₀ y q Ru Rt) (markedL n₀ y q Ru Rt)
                (markedU n₀ y q Ru Rt) Ru ⋏
              offSides (anchorJ y q) (markedS n₀ y q Ru Rt) (markedL n₀ y q Ru Rt)
                (markedU n₀ y q Ru Rt) Rt)))) :=
  have c := cut_rectangle (Γ := Γ) n₀ y q hn₀ hq
  have m := marked_rectangle (anchorJ y q) (cutS n₀ y q) (cutL n₀ y q) (cutU n₀ y q)
    (succ (anchorJ y q)) (theRoot n₀ y q) (append Ru Rt) c.andE₁ (cut_left_positive n₀ y q hn₀ hq)
    c.andE₂.andE₁ c.andE₂.andE₂
  .andI m.andE₁ (.andI m.andE₂.andE₁ (.andI m.andE₂.andE₂.andE₁ (.andI m.andE₂.andE₂.andE₂
    (off_sides_of_append _ _ _ _ _ _ (marked_off_sides_crossed _ (cutS n₀ y q) (cutL n₀ y q)
      (cutU n₀ y q) _ (crossed_append _ _ _ _ _ _ rightU rightT))))))

/-! ### The principal root list -/

/-- **No crossed entry of the principal root list lies on the right side**, for every rectangle of
the family with `1 ≤ S` and half-height `U/S ≤ H ≤ J + 8`. -/
theorem principal_crossed (q J L S X U H : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hL : Γ ⊢[PRAAx] le (num 8) L) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hS : Γ ⊢[PRAAx] le one S) (hU : Γ ⊢[PRAAx] le U (S*H)) :
    Γ ⊢[PRAAx] crossedRight J S X U (principalRoots q J L) := by
  unfold crossedRight
  refine .allI (.impI (.impI ?_))
  have key : ∀ R0 : PTm (n+1), R0 = principalRoots (Syn.shift q) (Syn.shift J) (Syn.shift L) →
      (((crossingBit (Syn.shift J) (Syn.shift S) (Syn.shift X) (Syn.shift U) (entry R0 (var 0)) ≐ one) ::
        lt (var 0) (length R0) :: Γ.map Fm.shift) ⊢[PRAAx]
        neg (realPositive (Syn.shift J) (entry R0 (var 0)) ≐
          two*rawDen (entry R0 (var 0))+realNegative (entry R0 (var 0)))) := by
    intro R0 h
    subst h
    have h8 : ((crossingBit (Syn.shift J) (Syn.shift S) (Syn.shift X) (Syn.shift U)
        (entry (principalRoots (Syn.shift q) (Syn.shift J) (Syn.shift L)) (var 0)) ≐ one) ::
        lt (var 0) (length (principalRoots (Syn.shift q) (Syn.shift J) (Syn.shift L))) ::
          Γ.map Fm.shift) ⊢[PRAAx] le (num 8) (Syn.shift L) := by
      simpa only [Syn.shift, PTm.subst_num] using (Order.shift_le hL).wk.wk
    have hHs : ((crossingBit (Syn.shift J) (Syn.shift S) (Syn.shift X) (Syn.shift U)
        (entry (principalRoots (Syn.shift q) (Syn.shift J) (Syn.shift L)) (var 0)) ≐ one) ::
        lt (var 0) (length (principalRoots (Syn.shift q) (Syn.shift J) (Syn.shift L))) ::
          Γ.map Fm.shift) ⊢[PRAAx] le (Syn.shift H) (Syn.shift J+num 8) := by
      simpa only [Syn.shift, PTm.subst_add, PTm.subst_num] using (Order.shift_le hH).wk.wk
    have hUs : ((crossingBit (Syn.shift J) (Syn.shift S) (Syn.shift X) (Syn.shift U)
        (entry (principalRoots (Syn.shift q) (Syn.shift J) (Syn.shift L)) (var 0)) ≐ one) ::
        lt (var 0) (length (principalRoots (Syn.shift q) (Syn.shift J) (Syn.shift L))) ::
          Γ.map Fm.shift) ⊢[PRAAx] le (Syn.shift U) (Syn.shift S*Syn.shift H) := by
      simpa only [Syn.shift, PTm.subst_mul] using (Order.shift_le hU).wk.wk
    have can := canonical_coefficient_at _ (var 0) (principal_roots_canonical (Syn.shift q)
      (Syn.shift J) (Syn.shift L) (Order.shift_one_le hq).wk.wk h8) Prf.hyp1
    exact crossed_root_right_ne (Syn.shift q) (Syn.shift J) (Syn.shift L) (Syn.shift S)
      (Syn.shift X) (Syn.shift U) (Syn.shift H) (var 0)
      (Order.shift_one_le hq).wk.wk h8 hHs (Order.shift_one_le hS).wk.wk hUs Prf.hyp1 can Prf.hyp0
  exact key _ (by simp only [Syn.shift, subst_principalRoots])

end Crossed

/-! ### The cutoffs -/

section Contour

/-- `crossedRight` for a list `R` at the marked cut rectangle of `Ru`, `Rt` at the cutoff `y`. -/
abbrev unitCrossed (Ru Rt R : PTm 1 → PTm 2) (y : PTm 1) : Fm PTm 2 :=
  crossedRight (unitJ y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y) (unitMarkU Ru Rt y) (R y)

/-- **The principal root list satisfies `crossedRight` at the marked cut rectangle**, for any two
lists `Ru`, `Rt` that fix the marks, in the root context at the cutoff `y`. -/
theorem unit_principal_crossed (Ru Rt : PTm 1 → PTm 2) (y : PTm 1) :
    rootContext unitContext cutoff y one ⊢[PRAAx] unitCrossed Ru Rt unitRoots y := by
  have c := cut_rectangle (Γ := unitContext) cutoff y one cutoff_ge (le_refl one)
  have m := marked_rectangle (anchorJ y one) (cutS cutoff y one) (cutL cutoff y one)
    (cutU cutoff y one) (succ (anchorJ y one)) (theRoot cutoff y one) (append (Ru y) (Rt y))
    c.andE₁ (cut_left_positive cutoff y one cutoff_ge (le_refl one)) c.andE₂.andE₁ c.andE₂.andE₂
  have hL : rootContext unitContext cutoff y one ⊢[PRAAx] le (num 8) (Syn.shift (reportLT cutoff)) :=
    of_outer cutoff y one (by
      simpa only [Syn.shift, PTm.subst_num] using
        Order.shift_le (report_length_paid (Γ := unitContext) cutoff cutoff_ge))
  have hq : rootContext unitContext cutoff y one ⊢[PRAAx] le one (Syn.shift (one : PTm 1)) := by
    simpa only [Syn.shift, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using
      (le_refl (one : PTm 2) : rootContext unitContext cutoff y one ⊢[PRAAx] le one one)
  have hH : rootContext unitContext cutoff y one ⊢[PRAAx]
      le (succ (succ (anchorJ y one))) (anchorJ y one+num 8) := by
    ipra_le 6
  have p := principal_crossed (Syn.shift (one : PTm 1)) (anchorJ y one) (Syn.shift (reportLT cutoff))
    (unitMarkS Ru Rt y) (unitMarkL Ru Rt y) (unitMarkU Ru Rt y) (succ (succ (anchorJ y one)))
    hq hL hH m.andE₁ m.andE₂.andE₂.andE₁
  have e : unitRoots y =
      principalRoots (Syn.shift (one : PTm 1)) (anchorJ y one) (Syn.shift (reportLT cutoff)) := by
    simp only [unitRoots, rootList, roots, anchorJ, Syn.shift, subst_principalRoots]
  rw [show unitCrossed Ru Rt unitRoots y = crossedRight (unitJ y) (unitMarkS Ru Rt y)
      (unitMarkL Ru Rt y) (unitMarkU Ru Rt y) (unitRoots y) from rfl, e]
  exact p

/-- `crossedRight` for the principal root list followed by a list `Rv`, from `crossedRight` for
`Rv`, at the marked cut rectangle of `append unitRoots Rv` and `Rt`. -/
theorem unit_principal_join_crossed (Rv Rt : PTm 1 → PTm 2) (y : PTm 1)
    (h : rootContext unitContext cutoff y one ⊢[PRAAx]
      unitCrossed (fun y => append (unitRoots y) (Rv y)) Rt Rv y) :
    rootContext unitContext cutoff y one ⊢[PRAAx]
      unitCrossed (fun y => append (unitRoots y) (Rv y)) Rt (fun y => append (unitRoots y) (Rv y)) y :=
  crossed_append _ _ _ _ _ _ (unit_principal_crossed (fun y => append (unitRoots y) (Rv y)) Rt y) h

/-- **`RiemannIPRA.RH` from a window that agrees with the reference model on the marked cut
rectangle, with only the crossed entries off the right side.** The hypotheses of
`WeightedContourRH.rh_of_reference_contour` with `rightU`, `rightT` replaced by
`unitCrossed Ru Rt Ru`, `unitCrossed Ru Rt Rt`. -/
theorem rh_of_reference_contour_crossed
    (Ru k Rt F H Q N t z T Pw d Ld M Kb e₂ ε D δ : PTm 1 → PTm 2)
    (K rb κ f r0 G Mw M₃ e₃ Hb Qb Nb Bc Dc : PTm 1 → PTm 2)
    (hF : AtCutoffs fun y => le one (F y)) (hT : AtCutoffs fun y => le one (T y))
    (live : AtCutoffs fun y => lt (k y) (length (Ru y)))
    (same : AtCutoffs fun y => entry (Ru y) (k y) ≐ unitRoot y)
    (none : AtCutoffs fun y =>
      crossingCount (unitJ y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y) (unitMarkU Ru Rt y) (Rt y) ≐
        zero)
    (rightU : AtCutoffs fun y => unitCrossed Ru Rt Ru y)
    (rightT : AtCutoffs fun y => unitCrossed Ru Rt Rt y)
    (capsU : AtCutoffs fun y =>
      capped (unitJ y) (unitMarkS Ru Rt y) (unitMarkU Ru Rt y) (Ru y) (H y) (Q y))
    (capsT : AtCutoffs fun y =>
      capped (unitJ y) (unitMarkS Ru Rt y) (unitMarkU Ru Rt y) (Rt y) (H y) (Q y))
    (hN : AtCutoffs fun y =>
      le (minDegree (H y) (Q y) (perimeterBound (succ (succ (unitJ y)))) one (T y)) (N y))
    (hM : AtCutoffs fun y =>
      le (minMesh (N y) (perimeterBound (succ (succ (unitJ y)))) one (T y)) (F y))
    (hm : AtCutoffs fun y => le (num 36*T y) (F y))
    (hp : AtCutoffs fun y => le (num 30*T y) (unit (t y)))
    (hP : AtCutoffs fun y => length (Pw y) ≐ succ (d y))
    (hLd : AtCutoffs fun y => le one (Ld y))
    (capP : AtCutoffs fun y => diskCap (Pw y) (two*Ld y) one (M y) one)
    (hc : AtCutoffs fun y =>
      bounded (centered (unitJ y) (leftOn (mesh F Ru Rt y) (unitMarkL Ru Rt y))
        (mesh F Ru Rt y*unitMarkS Ru Rt y) zero (mesh F Ru Rt y*unitMarkU Ru Rt y)) (Kb y)
        (mesh F Ru Rt y*unitMarkS Ru Rt y))
    (hhalf : AtCutoffs fun y => le two (Ld y*(mesh F Ru Rt y*unitMarkS Ru Rt y)))
    (room : AtCutoffs fun y =>
      le (Kb y+(widthOn (mesh F Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)+
        heightOn (mesh F Ru Rt y) (unitMarkU Ru Rt y))) (Ld y*(mesh F Ru Rt y*unitMarkS Ru Rt y)))
    (hf : AtCutoffs fun y => qmul (f y) (reciprocal (f y)) ≐ qone)
    (capW : AtCutoffs fun y => diskCap (weightTable (f y) (r0 y)) (two*Ld y) one (Mw y) one)
    (capQ : AtCutoffs fun y =>
      diskCap (polyTable (K y) (rb y) (κ y) (f y) (r0 y)) (two*Ld y) one (M₃ y) one)
    (pay : AtCutoffs fun y => le
      ((heightOn (mesh F Ru Rt y) (unitMarkU Ru Rt y)*
        (widthOn (mesh F Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)*
          (num 16*(M y*Mw y))))*T y)
      (e₂ y*((mesh F Ru Rt y*unitMarkS Ru Rt y)*
        ((Ld y*(mesh F Ru Rt y*unitMarkS Ru Rt y))*(Ld y*(mesh F Ru Rt y*unitMarkS Ru Rt y))))))
    (payQ : AtCutoffs fun y => le
      ((heightOn (mesh F Ru Rt y) (unitMarkU Ru Rt y)*
        (widthOn (mesh F Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)*(num 16*M₃ y)))*T y)
      (e₃ y*((mesh F Ru Rt y*unitMarkS Ru Rt y)*
        ((Ld y*(mesh F Ru Rt y*unitMarkS Ru Rt y))*(Ld y*(mesh F Ru Rt y*unitMarkS Ru Rt y))))))
    (av0 : AtCutoffs fun y =>
      (crossingBit (unitJ y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y) (unitMarkU Ru Rt y) (r0 y) ≐
          zero) ⋎
        strictInterior (unitJ y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y) (unitMarkU Ru Rt y) (r0 y))
    (av1 : AtCutoffs fun y =>
      (crossingBit (unitJ y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y) (unitMarkU Ru Rt y)
          (chartOne (r0 y)) ≐ zero) ⋎
        strictInterior (unitJ y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y) (unitMarkU Ru Rt y)
          (chartOne (r0 y)))
    (miss : AtCutoffs fun y =>
      crossingBit (unitJ y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y) (unitMarkU Ru Rt y) (rb y) ≐
        zero)
    (hFG : AtCutoffs fun y => F y ≐ G y*rawDen (rb y))
    (hG : AtCutoffs fun y => le one (G y))
    (hHb : AtCutoffs fun y =>
      le (cap (unitJ y) (unitMarkS Ru Rt y) (unitMarkU Ru Rt y) (rb y)) (Hb y))
    (hQb : AtCutoffs fun y => le (unitMarkS Ru Rt y*rawDen (rb y)) (Qb y))
    (hDc : AtCutoffs fun y => le one (Dc y))
    (hres : AtCutoffs fun y => bounded (residue (K y) (rb y) (f y) (r0 y)) (Bc y) (Dc y))
    (hNb : AtCutoffs fun y =>
      le (minDegree (Hb y) (Qb y) (perimeterBound (succ (succ (unitJ y)))) (Bc y) (T y)) (Nb y))
    (hMb : AtCutoffs fun y =>
      le (minMesh (Nb y) (perimeterBound (succ (succ (unitJ y)))) (Bc y) (T y)) (G y))
    (hD : AtCutoffs fun y => le one (D y))
    (bottom : AtCutoffs fun y =>
      chartAgreeH (unitJ y) (mesh F Ru Rt y*unitMarkS Ru Rt y) (mesh F Ru Rt y*unitMarkU Ru Rt y)
        (K y) (rb y) (κ y) (f y) (r0 y) (Ru y) (Rt y) (Pw y)
        (leftOn (mesh F Ru Rt y) (unitMarkL Ru Rt y)) zero
        (widthOn (mesh F Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)) (ε y) (D y))
    (top : AtCutoffs fun y =>
      chartAgreeH (unitJ y) (mesh F Ru Rt y*unitMarkS Ru Rt y) (mesh F Ru Rt y*unitMarkU Ru Rt y)
        (K y) (rb y) (κ y) (f y) (r0 y) (Ru y) (Rt y) (Pw y)
        (leftOn (mesh F Ru Rt y) (unitMarkL Ru Rt y))
        (zero+heightOn (mesh F Ru Rt y) (unitMarkU Ru Rt y))
        (widthOn (mesh F Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)) (ε y) (D y))
    (right : AtCutoffs fun y =>
      chartAgreeV (unitJ y) (mesh F Ru Rt y*unitMarkS Ru Rt y) (mesh F Ru Rt y*unitMarkU Ru Rt y)
        (K y) (rb y) (κ y) (f y) (r0 y) (Ru y) (Rt y) (Pw y) zero
        (leftOn (mesh F Ru Rt y) (unitMarkL Ru Rt y)+
          widthOn (mesh F Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y))
        (heightOn (mesh F Ru Rt y) (unitMarkU Ru Rt y)) (ε y) (D y))
    (left : AtCutoffs fun y =>
      chartAgreeV (unitJ y) (mesh F Ru Rt y*unitMarkS Ru Rt y) (mesh F Ru Rt y*unitMarkU Ru Rt y)
        (K y) (rb y) (κ y) (f y) (r0 y) (Ru y) (Rt y) (Pw y) zero
        (leftOn (mesh F Ru Rt y) (unitMarkL Ru Rt y))
        (heightOn (mesh F Ru Rt y) (unitMarkU Ru Rt y)) (ε y) (D y))
    (perimeter : AtCutoffs fun y =>
      le (((Mw y*ε y)*(two*(rowCount (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)+
        two*unitMarkU Ru Rt y)))*T y) (δ y*(D y*unitMarkS Ru Rt y)))
    (budget : AtCutoffs fun y =>
      lt (num 5*length (Ru y)+num 5*length (Rt y)+δ y+(e₂ y+e₃ y+one)) (num 6*T y)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  have excl : ∀ y, IsCutoff y → RootExclusion unitContext cutoff y one := fun y hy =>
    have m := marked_cut_rectangle_crossed cutoff y one (Ru y) (Rt y) cutoff_ge (le_refl one)
      (rightU y hy) (rightT y hy)
    reference_contour_contradiction (unitJ y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)
      (unitMarkU Ru Rt y) (succ (succ (unitJ y))) (Ru y) (Rt y) (F y) (H y) (Q y) (N y) (t y)
      (z y) (T y) (Pw y) (d y) (Ld y) (M y) (Kb y) (e₂ y) (ε y) (D y) (δ y) (K y) (rb y) (κ y)
      (f y) (r0 y) (G y) (Mw y) (M₃ y) (e₃ y) (Hb y) (Qb y) (Nb y) (Bc y) (Dc y) Fm.bot
      m.andE₁ m.andE₂.andE₁ m.andE₂.andE₂.andE₁ (hF y hy) (hT y hy)
      m.andE₂.andE₂.andE₂.andE₂.andE₁ m.andE₂.andE₂.andE₂.andE₂.andE₂ (capsU y hy) (capsT y hy)
      (hN y hy) (hM y hy) (hm y hy) (hp y hy)
      (count_ne_of_entry (unitJ y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y) (unitMarkU Ru Rt y)
        (Ru y) (Rt y) (k y) (unitRoot y) (live y hy) (same y hy) m.andE₂.andE₂.andE₂.andE₁
        (none y hy))
      (hP y hy) (hLd y hy) (capP y hy) (hc y hy) (hhalf y hy) (room y hy) (hf y hy) (capW y hy)
      (capQ y hy) (pay y hy) (payQ y hy) (av0 y hy) (av1 y hy) (miss y hy) (hFG y hy) (hG y hy)
      (hHb y hy) (hQb y hy) (hDc y hy) (hres y hy) (hNb y hy) (hMb y hy) (hD y hy) (bottom y hy)
      (top y hy) (right y hy) (left y hy) (perimeter y hy) (budget y hy)
  rh_of_root_exclusion (excl _ (Or.inl rfl)) (excl _ (Or.inr rfl))


end Contour

#print axioms crossed_of_off_right
#print axioms crossed_of_count_zero
#print axioms crossed_append
#print axioms marked_off_sides_crossed
#print axioms marked_cut_rectangle_crossed
#print axioms principal_crossed
#print axioms unit_principal_crossed
#print axioms unit_principal_join_crossed
#print axioms rh_of_reference_contour_crossed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WeightedContourCrossedRight
