import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedContourStrictCrossing
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftNonprincipalBinCount
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftExteriorFold850
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalMarkedResidual
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalSelectedDiskScorerCap
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedPrincipalCrossedRootCount
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Right.RetainedRightCrossingSeparation

/-! The actual marked nonprincipal rectangle and its signed crossed-root count. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedNonprincipalMarkedGeometry

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (canonical positive_product)
open GaussianRationalL1 (rawDen)
open GaussianRationalSyntheticDivision (canonicalCoefficients canonical_coefficient_at)
open GaussianTaylorSplitCore (returned_status returned_roots_canonical)
open GeneratedExponentTables (block count subst_count)
open NonprincipalExponentTaylorSplit (source status)
open QuadraticTaylorSplit (horizon splitStage)
open RetainedContourStrictCrossing (strict_crossing_of_right_ne)
open RetainedHorizontalChartProduct (chartLeading)
open RetainedHorizontalContourClearance (heightGuard)
open RetainedHorizontalMarkedResidual (height_mesh_positive left_mesh_positive marked_height_guards)
open RetainedHorizontalMarkSearch (findMark)
open RetainedHorizontalNonprincipalCenter (split_success bin_center_lower)
open RetainedHorizontalNonprincipalChart (nonprincipalBinChart)
open RetainedHorizontalReportCharge (denominator upperNumerator chargeArgument)
open RetainedHorizontalSelectedDiskScorerCap (nonprincipalRoots subst_nonprincipalRoots)
open RetainedHorizontalWideChart (binCenter)
open RetainedInteriorRootSquare (strictInterior realPositive realNegative)
open RetainedLeftBinChartProduct (bin_split_product)
open RetainedLeftBinDiskCount (binCount)
open RetainedLeftBinDiskFactorization (full_chart_count_power_at_radius)
open RetainedLeftBinMask (mask)
open RetainedLeftCommonCharge (chargeBody chargeDenominator)
open RetainedLeftExteriorFold850 (computedBinTable)
open RetainedLeftNonprincipalBinCount (computed_nonprincipal_left_mark)
open RetainedLeftWeightedScore (reportBudget reportScoreBody reportScoreData)
open RetainedNonprincipalCircleCap (actual_nonprincipal_mark actual_bin_circle_cap)
open RetainedRadiusMark (radiusMark)
open RetainedRectangleRootSelection (crossingBit meshDenominator leftNumerator heightNumerator)
open RetainedRightCrossingSeparation (crossed_root_right_ne)
open RetainedSelectedMeshSchedule (reportHeightDivisions reportLeftDivisions safetyDenominator)
open RetainedSelectedSignedRectangleClock (selected_height_interval)
open RetainedSignedRectangleClock (selected_left_at_least_quarter)
open RetainedVerticalContourClearance (realGuard)
open RetainedDiskCountCharge (tight_disk_count_le_upper_charge)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem roots_canonical (q ordinal J k : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hk : Γ ⊢[PRAAx] le (num 550) k) :
    Γ ⊢[PRAAx] canonicalCoefficients (nonprincipalRoots q ordinal J k) := by
  let T := entry (block q) ordinal
  let S := source (sndT T) q (fstT T) J (succ k)
  let B := horizon q J (succ k)
  let t := splitStage q J k
  exact returned_roots_canonical S B t
    ((returned_status S B t).eqSymm.eqTrans (split_success q ordinal J k hq ho hk))

/-- The computed left score and radius mark give strict interior at every
crossed occurrence of the actual nonprincipal split. -/
theorem marked_geometry (q ordinal J k y h : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hk : Γ ⊢[PRAAx] le (num 550) k) :
    let R := nonprincipalRoots q ordinal J k
    let N := reportLeftDivisions R J y h
    let M := reportHeightDivisions R
    let lo := computedBinTable J R false
    let hi := computedBinTable J R true
    let a := RetainedLeftMarkAggregate.findMark (reportScoreBody mask chargeBody)
      (reportScoreData J h R N chargeDenominator q hi lo) J R N (reportBudget chargeBody J h R q)
    let b := findMark q J R (radiusMark J R true) (radiusMark J R false)
    let S := meshDenominator N M
    let X := leftNumerator N M a
    let U := heightNumerator J N M b
    let s (x : PTm n) := Syn.shift x
    let i : PTm (n+1) := var 0
    let z := entry (s R) i
    let hit := crossingBit (s J) (s S) (s X) (s U) z ≐ one
    Γ ⊢[PRAAx] le one S ⋏ le S (num 4*X) ⋏ le U (S*succ J) ⋏
      .all (lt i (length (s R)) ⟶ (hit ⟶ strictInterior (s J) (s S) (s X) (s U) z)) := by
  intro R N M lo hi a b S X U s i z hit
  let E := safetyDenominator R
  have hN := left_mesh_positive (Γ := Γ) R J y h
  have hM := height_mesh_positive (Γ := Γ) R
  have hS : Γ ⊢[PRAAx] le one S :=
    positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 7)) hN) hM
  have height := (actual_nonprincipal_mark q ordinal J k hq ho hk).andE₁
  have hU : Γ ⊢[PRAAx] le U (S*succ J) := (selected_height_interval J N M b height).andE₂
  have horizontal : Γ ⊢[PRAAx] heightGuard R S zero U one E ⋏ heightGuard R S U zero one E :=
    marked_height_guards q J R (radiusMark J R true) (radiusMark J R false) N height
  have left : Γ ⊢[PRAAx] realGuard R J X S one E :=
    (computed_nonprincipal_left_mark q ordinal J h k y h hq ho hk).andE₂.andE₁
  refine .andI hS (.andI (selected_left_at_least_quarter N M a) (.andI hU (.allI (.impI ?_))))
  let Δ := lt i (length (s R)) :: Γ.map Fm.shift
  have live : Δ ⊢[PRAAx] lt i (length (s R)) := .hyp0
  have hs : Δ ⊢[PRAAx] le one (s S) := (Order.shift_one_le hS).wk
  have hb : Δ ⊢[PRAAx] heightGuard (s R) (s S) zero (s U) one (s E) := by
    simpa [s, Δ, Fm.shift, Syn.shift] using horizontal.andE₁.shift.wk
  have ht : Δ ⊢[PRAAx] heightGuard (s R) (s S) (s U) zero one (s E) := by
    simpa [s, Δ, Fm.shift, Syn.shift] using horizontal.andE₂.shift.wk
  have hl : Δ ⊢[PRAAx] realGuard (s R) (s J) (s X) (s S) one (s E) := by
    simpa [s, Δ, Fm.shift, Syn.shift] using left.shift.wk
  have avoid : Δ ⊢[PRAAx] hit ⟶ neg (realPositive (s J) z ≐ two*rawDen z+realNegative z) := by
    refine .impI ?_
    let Θ := hit :: Δ
    let R' := nonprincipalRoots (s q) (s ordinal) (s J) (s k)
    have sh : s R = R' := by simp only [s,R,R',Syn.shift,subst_nonprincipalRoots]
    have hqo : Θ ⊢[PRAAx] le one (s q) := (Order.shift_one_le hq).wk.wk
    have hoor : Θ ⊢[PRAAx] lt (s ordinal) (count (s q)) := by
      simpa only [s,Syn.shift,Fm.shift,subst_lt,subst_count] using ho.shift.wk.wk
    have hko : Θ ⊢[PRAAx] le (num 550) (s k) := by
      simpa only [s,Syn.shift,Fm.shift,subst_le,PTm.subst_num] using hk.shift.wk.wk
    have hUo : Θ ⊢[PRAAx] le (s U) (s S*succ (s J)) := by
      simpa only [s,Syn.shift,Fm.shift,subst_le,PTm.subst_mul,PTm.subst_succ] using hU.shift.wk.wk
    have hH : Θ ⊢[PRAAx] le (succ (s J)) (s J+num 8) :=
      le_congr (succ_eq_add_one _).eqSymm (.eqRefl _) (add_le_add_left _ (Common.one_le_succ (num 7)))
    have vis : Θ ⊢[PRAAx] lt i (length R') := sh ▸ live.wk
    have cross : Θ ⊢[PRAAx] crossingBit (s J) (s S) (s X) (s U) (entry R' i) ≐ one := by
      rw [← sh]
      exact (Prf.hyp0 : Θ ⊢[PRAAx] hit)
    have can := canonical_coefficient_at R' i (roots_canonical (s q) (s ordinal) (s J) (s k) hqo hoor hko) vis
    have ne := crossed_root_right_ne (s q) (s ordinal) (s J) (s k) (s S) (s X) (s U) (succ (s J)) i
      hqo hoor hH hko hs.wk hUo (split_success (s q) (s ordinal) (s J) (s k) hqo hoor hko) vis can cross
    change Θ ⊢[PRAAx] neg (realPositive (s J) (entry R' i) ≐ two*rawDen (entry R' i)+realNegative (entry R' i)) at ne
    simpa only [← sh] using ne
  exact strict_crossing_of_right_ne (s R) (s J) (s S) (s X) (s U) (s E) i hs live hb ht avoid hl

/-- The same tight disk count as for the principal chart applies at every
nonprincipal signed bin because the circle cap and center margin agree. -/
theorem crossed_root_count (q ordinal J k S X U j : PTm n) (top : Bool)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hk : Γ ⊢[PRAAx] le (num 550) k) (hj : Γ ⊢[PRAAx] le j J)
    (hS : Γ ⊢[PRAAx] le one S) (hX : Γ ⊢[PRAAx] le S (num 4*X))
    (hU : Γ ⊢[PRAAx] le U (S*succ J)) :
    let R := nonprincipalRoots q ordinal J k
    let s (x : PTm n) := Syn.shift x
    let i : PTm (n+1) := var 0
    (Γ ⊢[PRAAx] .all (lt i (length (s R)) ⟶
      (crossingBit (s J) (s S) (s X) (s U) (entry (s R) i) ≐ one ⟶
        strictInterior (s J) (s S) (s X) (s U) (entry (s R) i)))) →
    (Γ ⊢[PRAAx] le (denominator q j (num 16)*binCount (RetainedCrossedRootBinMask.mask top) R
      (RetainedCrossedRootBinMask.data J S X U R j)) (num 14*upperNumerator q j (num 16))) := by
  intro R s i strict
  let A := entry (block q) ordinal
  let C := source (sndT A) q (fstT A) J (succ k)
  let B := horizon q J (succ k)
  let T := splitStage q J k
  let P := nonprincipalBinChart (sndT A) q (fstT A) J j k top
  let data := RetainedCrossedRootBinMask.data J S X U R j
  let mask := RetainedCrossedRootBinMask.mask top
  let N := binCount mask R data
  have hs : Γ ⊢[PRAAx] GaussianTaylorSplitCore.status C B ≐ one :=
    (returned_status C B T).eqSymm.eqTrans (split_success q ordinal J k hq ho hk)
  have power : Γ ⊢[PRAAx] le (pw (num 14) N) (chargeArgument q j*pw (num 13) N) :=
    full_chart_count_power_at_radius mask q j R data (binCenter J j top) P (chartLeading C B T)
      (num 13) (num 14) (Common.one_le_succ (num 13))
      (RetainedCrossedRootBinMask.assigned_binary J S X U R j top)
      (RetainedCrossedRootBinMask.assigned_tight_radius J S X U R j top hS hX hU
        (roots_canonical q ordinal J k hq ho hk) strict)
      (bin_split_product C B T J j top hs) (actual_bin_circle_cap q ordinal J j k top hj hq ho hk)
      (bin_center_lower q ordinal J j k top hj hq ho hk)
  exact tight_disk_count_le_upper_charge q j N hq power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedNonprincipalMarkedGeometry
