import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedNonprincipalMarkedCut
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Poisson.CountedDiskCauchyKernelDistance
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedCrossedRootBinRadius

/-! The original mesh pays the nonprincipal Horner transport from a
crossed root to its rounded active vertex. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedNonprincipalGridTransport

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskCauchyKernelDistance (evaluation_distance_paid)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedGridResolutionTerm (resolutionT)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianNameArithmetic (sum_distance)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_den
  distance_symmetric distance_triangle_same)
open GaussianRationalHorner (canonical canonical_pair evaluate)
open GaussianRationalInvertibleNorm (qmul_roundtrip)
open GaussianRationalL1 (rawDen)
open GaussianRationalMetric (bounded distanceBounded qsub qsub_canonical qnegative)
open GaussianRationalPolynomialDilation (dilated_length)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qadd_congr qone)
open GaussianRationalTravelScaling (inverse inverse_radius)
open GaussianReconstructionRoots (norm_from_distance)
open GaussianTaylorSplitCore (degree returnedPolynomial returned_status)
open GeneratedExponentTables (block count)
open NonprincipalExponentTaylorSplit (source)
open PrincipalRightGridFormula (denominatorT denominator_positive denominator_le_of_active)
open PrincipalTaylorActiveAgreement (sampling_denominator)
open PrincipalTaylorPrescribedBudget (prescribedStage)
open QuadraticRightBoxGrid (centeredVertex)
open QuadraticTaylorSplit (horizon splitStage)
open QuarticTaylorCoefficientProgram (anchor)
open RationalNormalForm (normalize_well_formed)
open RetainedCrossedRootBin (binIndex bin_sign crossed_bin_bounds)
open RetainedCrossedRootBinRadius (assigned_normalized_bin_radius)
open RetainedHorizontalChartProduct (bin_split_chart_value)
open RetainedHorizontalNonprincipalCenter (split_success)
open RetainedHorizontalNonprincipalChart (nonprincipalBinChart)
open RetainedHorizontalWideChart (binCenter binAtPoint diskRadius)
open RetainedInteriorKernelCoordinates (rootAbscissa)
open RetainedInteriorRootSquare (strictInterior imagPositive imagNegative)
open RetainedLeftBinDiskCount (normalizedRoot)
open RetainedLeftReportQuotientBound (report_split_stage_paid)
open RetainedNonprincipalCircleCap (actual_bin_circle_cap)
open RetainedNonprincipalMarkedCut (active_floor_vertex)
open RetainedRectangleRootSelection (crossingBit)
open RetainedRightCrossingSeparation (rightVertexRow)
open RetainedTaylorRightEdgeSplitMargin (vertex_radius)
open RetainedTaylorSplitValueError (scheduled_error)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem chart_point (J j z : PTm n) (top : Bool)
    (hz : Γ ⊢[PRAAx] canonical z) :
    Γ ⊢[PRAAx] binAtPoint J j (normalizedRoot (binCenter J j top) z) top ≐ z := by
  let c := binCenter J j top
  let t : PTm n := inverse (num 63) (num 32)
  have h : Γ ⊢[PRAAx] GaussianRationalHorner.qmul diskRadius t ≐ qone :=
    (qmul_commutative _ _).eqTrans (inverse_radius _ _ (Common.one_le_succ (num 62))
      (Common.one_le_succ (num 31)))
  exact (qadd_congr (.eqRefl _) (qmul_roundtrip diskRadius t (qsub z c) h (qsub_canonical z c))).eqTrans
    (GaussianRationalLinearProduct.add_sub_right c z hz)

private theorem chart_distance (z w c A V : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hnear : Γ ⊢[PRAAx] distanceBounded z w A V) :
    Γ ⊢[PRAAx] distanceBounded (normalizedRoot c z) (normalizedRoot c w) A V := by
  let t : PTm n := inverse (num 63) (num 32)
  let d := qnegative c
  have h63 := Common.one_le_succ (Γ := Γ) (num 62)
  have ht : Γ ⊢[PRAAx] bounded t one one :=
    bounded_radius_mono _ _ _ _ _ h63 (le_refl _) (by ipra_le 31) (radius_bounded (num 32) (num 63) h63)
  have sub : Γ ⊢[PRAAx] distanceBounded (qsub z c) (qsub w c) A V :=
    distance_congr (.eqRefl _) (.eqRefl _) (add_zero _) (.eqRefl _)
      (sum_distance z w d d A zero V hV hnear (distance_refl_zero d V hV))
  exact distance_congr (.eqRefl _) (.eqRefl _) (one_mul _) (.eqRefl _) (distance_mul_left_one hV ht sub)

private theorem cauchy_budget (q J L j : PTm n)
    (hj : Γ ⊢[PRAAx] le j J) (hL : Γ ⊢[PRAAx] le one L) :
    let H := J+num 8
    let D := resolutionT q L H
    let V := denominatorT q L H D
    let M := num 200*q*(j+num 8)*(j+num 8)
    Γ ⊢[PRAAx] le ((M*(num 225*two))*(num 4*(num 4*D))) V := by
  intro H D V M
  let X := H+num 14
  let B := num 8*D*(num 262144*q*pw X two)
  have height : Γ ⊢[PRAAx] le (j+num 8) X :=
    le_trans (add_le_add_right (num 8) hj) (le_add_right H (num 14))
  have square : Γ ⊢[PRAAx] le ((j+num 8)*(j+num 8)) (pw X two) :=
    le_congr (.eqRefl _) ((pw_succ X one).eqTrans
      (congrMul (Common.pw_one X) (.eqRefl X))).eqSymm (sq_le_sq height)
  have localBound : Γ ⊢[PRAAx] le ((M*(num 225*two))*(num 4*(num 4*D))) B := by
    dsimp only [B,M]
    have step := mul_le_mul_left (num 1440000*D*q) square
    have scale : Γ ⊢[PRAAx] le (num 1440000*D*q*pw X two) (num 8*D*(num 262144*q*pw X two)) := by
      ipra_le 657152*sl (zero_le (D*q*pw X two))
    exact le_trans (le_congr (by ipra_ring) (.eqRefl _) step) scale
  have large : Γ ⊢[PRAAx] le one (num 16*L) :=
    Common.one_le_mul _ _ (Common.one_le_succ (num 15)) hL
  exact le_trans localBound (le_congr (Common.mul_one_right B) (.eqRefl _) (mul_le_mul_left B large))

/-- The certified floor vertex and its actual crossed root evaluate within
one half of the margin in the nonprincipal report's scheduled table. -/
theorem scheduled_floor_transport (q ordinal J L S X U r : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hL : Γ ⊢[PRAAx] le one L) (hS : Γ ⊢[PRAAx] le one S) (hX : Γ ⊢[PRAAx] le S (num 4*X))
    (hU : Γ ⊢[PRAAx] le U (S*succ J))
    (hc : Γ ⊢[PRAAx] canonical r) (hit : Γ ⊢[PRAAx] crossingBit J S X U r ≐ one)
    (hi : Γ ⊢[PRAAx] strictInterior J S X U r)
    (bad : Γ ⊢[PRAAx] lt ((num 8*L+one)*rawDen r) ((num 16*L)*rootAbscissa J r)) :
    let H := J+num 8
    let D := resolutionT q L H
    let V := denominatorT q L H D
    let A := entry (block q) ordinal
    let k := reportSplitStage q J L
    let P := source (sndT A) q (fstT A) J (succ k)
    let i := quo (V*rootAbscissa J r) (rawDen r)
    let j := quo (V*rightVertexRow H r) (rawDen r)
    let w := centeredVertex J V H i j
    Γ ⊢[PRAAx] distanceBounded (evaluate P w) (evaluate P r) one (two*D) := by
  intro H D V A k P i j w
  let B := horizon q J (succ k)
  let T := splitStage q J k
  let Q := returnedPolynomial P B T
  let b := binIndex r
  let M := num 200*q*(b+num 8)*(b+num 8)
  let E := num 4*D
  have hD : Γ ⊢[PRAAx] le one D := unit_positive _
  have hV := denominator_positive q L H D hq hL hD
  have hE : Γ ⊢[PRAAx] le one E := Common.one_le_mul _ _ (Common.one_le_succ (num 3)) hD
  have grid := active_floor_vertex q ordinal J L S X U r hq ho hL hS hX hU hc hit hi bad
  have cw : Γ ⊢[PRAAx] canonical w := canonical_pair _ _
    (normalize_well_formed _ _ hV) (normalize_well_formed _ _ hV)
  have lim := denominator_le_of_active q L H D i grid.andE₁
  have lq : Γ ⊢[PRAAx] le V (num 32*i) := le_trans lim (by ipra_le 30*sl (zero_le i))
  have row' : Γ ⊢[PRAAx] le j (two*H*V) := Order.le_of_lt_succ grid.andE₂.andE₂.andE₁
  have row : Γ ⊢[PRAAx] le j (two*(V*H)) :=
    le_congr (.eqRefl _) ((mul_assoc two H V).eqTrans (congrMul (.eqRefl _) (mul_comm H V))) row'
  have rw' := vertex_radius q ordinal J V H i j hq ho hV lq
    (Order.le_of_lt_succ grid.andE₂.andE₁) row (le_refl H)
  have hk := report_split_stage_paid q J L hq hL
  have hs := split_success q ordinal J k hq ho hk
  have tag := (returned_status P B T).eqSymm.eqTrans hs
  have hb := (crossed_bin_bounds J S X U r hU hi).andE₁
  have budget : Γ ⊢[PRAAx] le ((M*(num 225*two))*(num 4*E)) V := cauchy_budget q J L b hb hL
  have mpos : Γ ⊢[PRAAx] le one M := by
    dsimp only [M]
    have ht : Γ ⊢[PRAAx] le one (b+num 8) := le_trans (Common.one_le_succ (num 7)) (le_add_left _ _)
    exact Common.one_le_mul _ _ (Common.one_le_mul _ _ (Common.one_le_mul _ _ (Common.one_le_succ (num 199)) hq) ht) ht
  have big : Γ ⊢[PRAAx] le (num 420) V := by
    have e : Γ ⊢[PRAAx] le one (num 4*E) := Common.one_le_mul _ _ (Common.one_le_succ (num 3)) hE
    have lower : Γ ⊢[PRAAx] le (num 225*two) ((M*(num 225*two))*(num 4*E)) :=
      le_congr (by ipra_ring) (.eqRefl _) (Common.mul_le_mul (mul_le_mul_right (num 225*two) mpos) e)
    have small : Γ ⊢[PRAAx] le (num 420) (num 225*two) := by ipra_le 30
    exact le_trans small (le_trans lower budget)
  have split (top : Bool) :
      Γ ⊢[PRAAx] (if top then le (imagNegative r) (imagPositive r) else le (imagPositive r) (imagNegative r)) ⟶
        distanceBounded (evaluate Q w) (evaluate Q r) one E := by
    refine .impI ?_
    let Δ := (if top then le (imagNegative r) (imagPositive r) else le (imagPositive r) (imagNegative r)) :: Γ
    have sgn : Δ ⊢[PRAAx] if top then le (imagNegative r) (imagPositive r) else le (imagPositive r) (imagNegative r) :=
      Prf.hyp0
    let c := binCenter J b top
    let u := normalizedRoot c w
    let v := normalizedRoot c r
    let C := nonprincipalBinChart (sndT A) q (fstT A) J b k top
    have len : Δ ⊢[PRAAx] length C ≐ succ (degree P B) := dilated_length _ _ _
    have cap := actual_bin_circle_cap (Γ := Δ) q ordinal J b k top hb.wk hq.wk ho.wk hk.wk
    have dv := assigned_normalized_bin_radius J S X U r top hS.wk hX.wk hU.wk hi.wk hc.wk sgn
    have near := chart_distance (Γ := Δ) w r c two V hV.wk
      (distance_symmetric _ _ _ _ hV grid.andE₂.andE₂.andE₂.andE₂).wk
    have h14 := Common.one_le_succ (Γ := Δ) (num 13)
    have h15 := Common.one_le_succ (Γ := Δ) (num 14)
    have uv := norm_from_distance u v two V (num 13) (num 14) hV.wk h14 near dv
    have boundedU : Δ ⊢[PRAAx] bounded u (num 14) (num 15) :=
      bounded_radius_mono _ _ _ _ _ (Common.one_le_mul _ _ hV.wk h14) h15 (by ipra_le sl big.wk) uv
    have boundedV : Δ ⊢[PRAAx] bounded v (num 14) (num 15) :=
      bounded_radius_mono _ _ _ _ _ h14 h15 (by ipra_le 1) dv
    have dist := evaluation_distance_paid C (degree P B) u v M two V E hV.wk hE.wk len cap boundedU boundedV near budget.wk
    have read (z : PTm n) (hz : Δ ⊢[PRAAx] canonical z) :
        Δ ⊢[PRAAx] evaluate C (normalizedRoot c z) ≐ evaluate Q z :=
      (bin_split_chart_value P B T J b (normalizedRoot c z) top tag.wk).eqTrans
        (GaussianRationalTranslation.evaluate_congr (.eqRefl _) (chart_point J b z top hz))
    exact distance_congr (read w cw.wk) (read r hc.wk) (.eqRefl _) (.eqRefl _) dist
  have body : Γ ⊢[PRAAx] distanceBounded (evaluate Q w) (evaluate Q r) one E :=
    (bin_sign r).orE ((split false).wk.impE (le_of_lt Prf.hyp0.andE₂))
      ((split true).wk.impE Prf.hyp0.andE₂)
  have ks : Γ ⊢[PRAAx] succ k ≐ prescribedStage q J L :=
    (Common.pos_of_one_le (le_trans Common.one_le_two (le_add_right two _))).eqSymm
  have ke := (congrAp2 powF ks (.eqRefl two)).eqTrans (sampling_denominator q J L)
  let F := num 8*D
  have hF : Γ ⊢[PRAAx] le one F := Common.one_le_mul _ _ (Common.one_le_succ (num 7)) hD
  have side (z : PTm n) (loc : Γ ⊢[PRAAx] bounded z (succ (anchor J)) one) :
      Γ ⊢[PRAAx] distanceBounded (evaluate P z) (evaluate Q z) one F :=
    distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) ke
      (scheduled_error q ordinal J k z (Common.pos_of_one_le hq) ho hs loc)
  have eqE : Γ ⊢[PRAAx] F ≐ two*E := by
    dsimp only [F,E]
    ipra_ring
  have midpoint : Γ ⊢[PRAAx] distanceBounded (evaluate Q w) (evaluate Q r) two F :=
    distance_radius_mono _ _ _ _ _ _ hE hF (le_congr (one_mul F).eqSymm eqE (le_refl F)) body
  have begin := distance_triangle_same (evaluate P w) (evaluate Q w) (evaluate Q r) one two F hF
    (side w rw') midpoint
  have finish := distance_triangle_same (evaluate P w) (evaluate Q r) (evaluate P r) (one+two) one F hF
    begin (distance_symmetric _ _ _ _ hF (side r grid.andE₂.andE₂.andE₂.andE₁))
  have eqF : Γ ⊢[PRAAx] F ≐ ((one+two)+one)*(two*D) := by
    dsimp only [F]
    ipra_ring
  exact distance_radius_mono _ _ _ _ _ _ hF (Common.one_le_mul _ _ Common.one_le_two hD)
    (le_congr eqF (one_mul F).eqSymm (le_refl F)) finish


open NonprincipalReportGridAcceptance (nonprincipalAt)
open OneSidedReportScaleTerms (reportHT reportJT reportLT)
open RetainedCrossedRootBin (realCut)
open RetainedHorizontalMarkSearch (findMark)
open RetainedHorizontalSelectedDiskScorerCap (nonprincipalRoots subst_nonprincipalRoots)
open RetainedLeftBinMask (mask)
open RetainedLeftCommonCharge (chargeBody chargeDenominator)
open RetainedLeftExteriorFold850 (computedBinTable)
open RetainedLeftWeightedScore (reportBudget reportScoreBody reportScoreData)
open RetainedNonprincipalMarkedCut (marked_cut_of_certificate_and_transport)
open RetainedNonprincipalMarkedGeometry (marked_geometry)
open RetainedRadiusMark (radiusMark)
open RetainedRectangleRootSelection (heightNumerator leftNumerator meshDenominator)
open RetainedSelectedMeshSchedule (reportHeightDivisions reportLeftDivisions)
open QuarticTaylorBudgets (strictBinaryLength_positive)
open GaussianTaylorSplitCore (returned_roots_canonical)
open GaussianRationalSyntheticDivision (canonical_coefficient_at)
open GeneratedExponentTables (subst_count)

set_option maxHeartbeats 1400000 in
/-- The original nonprincipal grid bit supplies the real cutoff of every
actual crossed occurrence at the original report marks. -/
theorem marked_cut_of_certificate (n₀ y q ordinal : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hcert : let A := entry (block q) ordinal
      Γ ⊢[PRAAx] nonprincipalAt (sndT A) q (fstT A) n₀ y ≐ one) :
    let h := reportHT y
    let J := reportJT q y
    let L := reportLT n₀
    let k := reportSplitStage q J L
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
    let r := entry (s R) i
    let hit := crossingBit (s J) (s S) (s X) (s U) r ≐ one
    Γ ⊢[PRAAx] .all (lt i (length (s R)) ⟶ hit ⟶ realCut (s J) (s L) r) := by
  intro h J L k R N M lo hi a b S X U s i r hit
  let A := entry (block (s q)) (s ordinal)
  let P := source (sndT A) (s q) (fstT A) (s J) (succ (s k))
  let H := s J+num 8
  let D := resolutionT (s q) (s L) H
  let V := denominatorT (s q) (s L) H D
  let col := quo (V*rootAbscissa (s J) r) (rawDen r)
  let row := quo (V*rightVertexRow H r) (rawDen r)
  let w := centeredVertex (s J) V H col row
  let bad := lt ((num 8*s L+one)*rawDen r) ((num 16*s L)*rootAbscissa (s J) r)
  have hL : Γ ⊢[PRAAx] le one L := strictBinaryLength_positive (two*n₀)
  have hk := report_split_stage_paid q J L hq hL
  have geom := marked_geometry q ordinal J k y h hq ho hk
  have transport : Γ ⊢[PRAAx] .all (lt i (length (s R)) ⟶ hit ⟶ bad ⟶
      distanceBounded (evaluate P w) (evaluate P r) one (two*D)) := by
    refine .allI (.impI (.impI (.impI ?_)))
    let Live := lt i (length (s R))
    let Δ := bad :: hit :: Live :: Γ.map Fm.shift
    have live : Δ ⊢[PRAAx] Live := Prf.hyp1.wk
    have cross : Δ ⊢[PRAAx] hit := Prf.hyp1
    let q' := s q
    let o' := s ordinal
    let J' := s J
    let L' := s L
    let k' := reportSplitStage q' J' L'
    let R' := nonprincipalRoots q' o' J' k'
    have shK : s k = k' := by
      simp only [s,Syn.shift,k,k',q',J',L',PrincipalRightLiteralEulerWindow.subst_reportSplitStage]
    have shR : s R = R' := by
      simp only [s,Syn.shift,R,subst_nonprincipalRoots,R',q',o',J',← shK]
    have hq' : Δ ⊢[PRAAx] le one q' := (Order.shift_one_le hq).wk.wk.wk
    have ho' : Δ ⊢[PRAAx] lt o' (count q') := by
      simpa only [q',o',s,Syn.shift,Fm.shift,subst_lt,subst_count] using ho.shift.wk.wk.wk
    have hL' : Δ ⊢[PRAAx] le one L' := (Order.shift_one_le hL).wk.wk.wk
    have hk' := report_split_stage_paid q' J' L' hq' hL'
    have hS' : Δ ⊢[PRAAx] le one (s S) := (Order.shift_one_le geom.andE₁).wk.wk.wk
    have hX' : Δ ⊢[PRAAx] le (s S) (num 4*s X) := by
      simpa only [s,Syn.shift,Fm.shift,subst_le,PTm.subst_mul,PTm.subst_num] using geom.andE₂.andE₁.shift.wk.wk.wk
    have hU' : Δ ⊢[PRAAx] le (s U) (s S*succ J') := by
      simpa only [J',s,Syn.shift,Fm.shift,subst_le,PTm.subst_mul,PTm.subst_succ]
        using geom.andE₂.andE₂.andE₁.shift.wk.wk.wk
    have strict : Δ ⊢[PRAAx] strictInterior J' (s S) (s X) (s U) r :=
      (geom.andE₂.andE₂.andE₂.allOpen.wk.wk.wk.impE live).impE cross
    have live' : Δ ⊢[PRAAx] lt i (length R') := shR ▸ live
    let C := source (sndT A) q' (fstT A) J' (succ k')
    let B := horizon q' J' (succ k')
    let T := splitStage q' J' k'
    have hc' := returned_roots_canonical C B T
      ((returned_status C B T).eqSymm.eqTrans (split_success q' o' J' k' hq' ho' hk'))
    have hc : Δ ⊢[PRAAx] canonical r := by
      change Δ ⊢[PRAAx] canonical (entry (s R) i)
      rw [shR]
      exact canonical_coefficient_at R' i hc' live'
    have near := scheduled_floor_transport q' o' J' L' (s S) (s X) (s U) r hq' ho' hL' hS' hX' hU' hc cross strict
      (Prf.hyp0 : Δ ⊢[PRAAx] bad)
    simpa only [P,shK,q',J'] using near
  exact marked_cut_of_certificate_and_transport n₀ y q ordinal hq ho hcert transport

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedNonprincipalGridTransport
