import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Bounds.NonprincipalReportGridAcceptance
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftReportQuotientBound
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorSplitValueError
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorActiveAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalNonprincipalCenter
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedPrincipalMarkedCut
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedNonprincipalMarkedGeometry

/-! The original rational vertex certificate and its error budget at
a returned nonprincipal root. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedNonprincipalMarkedCut

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedGridResolutionTerm (resolutionT)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_den)
open GaussianRationalHorner (evaluate qzero subst_evaluate)
open GaussianRationalLowerBounds (lower subst_lower norm_positive)
open GaussianRationalMetric (bounded distanceBounded qnormSq squaredTolerance subst_qnormSq)
open GaussianRationalRootLogDerivative (nonzero_of_norm_positive)
open GaussianRationalWeightedApartness (lower_after_relative_error)
open GaussianReconstructionRoots (distance_zero_iff)
open GeneratedExponentTables (block count)
open NonprincipalExponentTaylorSplit (source subst_source roots status)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE)
open RationalIntegerNormalization (normalize subst_normalize)
open NonprincipalReportGridAcceptance (nonprincipalAt nonprincipalAt_verify)
open OneSidedReportScaleTerms (reportJT reportLT)
open PrincipalRightGridFormula (denominatorT firstT samplingPrecisionT subst_denominatorT)
open PrincipalTaylorActiveAgreement (sampling_denominator)
open PrincipalTaylorPrescribedBudget (prescribedStage)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorBudgets (subst_strictBinaryLength)
open QuarticTaylorCoefficientProgram (anchor subst_anchor)
open RetainedHorizontalNonprincipalCenter (split_success)
open RetainedTaylorSplitValueError (listed_root_residual)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_vertex {m : ℕ} (σ : Fin n → PTm m) (J S H i j : PTm n) :
    Syn.subst σ (centeredVertex J S H i j) =
      centeredVertex (Syn.subst σ J) (Syn.subst σ S) (Syn.subst σ H) (Syn.subst σ i) (Syn.subst σ j) := by
  simp only [centeredVertex,subst_pairT,RationalIntegerNormalization.subst_normalize,ZT.subst,
    subst_anchor,PTm.subst_mul]

/-- At any pair of valid active indices, the accepted original bit gives
the literal lower bound for the scheduled nonprincipal value. -/
theorem active_vertex_lower {m : ℕ} (σ : Fin n → PTm m) (C q t N y : PTm n) (i j : PTm m)
    (hcert : Γ ⊢[PRAAx] nonprincipalAt C q t N y ≐ one) :
    let C' := Syn.subst σ C
    let q' := Syn.subst σ q
    let t' := Syn.subst σ t
    let J := Syn.subst σ (reportJT q y)
    let L := Syn.subst σ (reportLT N)
    let H := J+num 8
    let D := resolutionT q' L H
    let S := denominatorT q' L H D
    let Δ := Γ.map (fun f => f.subst σ)
    Δ ⊢[PRAAx] lt i (succ (num 4*S)) ⟶ lt j (succ (two*H*S)) ⟶ le (firstT q' L H D) i ⟶
      lower (evaluate (source C' q' t' J (samplingPrecisionT D)) (centeredVertex J S H i j)) one D := by
  intro C' q' t' J L H D S Δ
  let J₀ := reportJT q y
  let L₀ := reportLT N
  let H₀ := J₀+num 8
  let D₀ := resolutionT q L₀ H₀
  let S₀ := denominatorT q L₀ H₀ D₀
  let up (x : PTm n) := Syn.shift (Syn.shift x)
  let col : PTm (n+2) := var 1
  let row : PTm (n+2) := var 0
  have all := (nonprincipalAt_verify (Γ := Γ) C q t N y).iffMp hcert
  have h : (Γ.map Fm.shift).map Fm.shift ⊢[PRAAx]
      lt col (up (succ (num 4*S₀))) ⟶ lt row (up (succ (two*H₀*S₀))) ⟶
      le (up (firstT q L₀ H₀ D₀)) col ⟶
        rationalLE (normalize (ZT.ofNat one) (up D₀*up D₀))
          (qnormSq (evaluate (source (up C) (up q) (up t) (up J₀) (up (samplingPrecisionT D₀)))
            (centeredVertex (up J₀) (up S₀) (up H₀) col row))) :=
    all.allOpen.allOpen
  let ρ : Fin (n+2) → PTm m := Fin.cases j (Fin.cases i σ)
  have term (u : PTm n) : Syn.subst ρ (up u) = Syn.subst σ u := by
    simp only [up,Syn.shift,Syn.subst_subst,Syn.subst_var,ρ,Fin.cases_succ]
  have fml (u : Fm PTm n) : (u.shift.shift).subst ρ = u.subst σ := by
    simp only [Fm.shift,Fm.subst_subst,ρ]
    rfl
  have v1 : ρ 1 = i := rfl
  have v0 : ρ 0 = j := rfl
  have raw : Δ ⊢[PRAAx] lt i (succ (num 4*S)) ⟶ lt j (succ (two*H*S)) ⟶ le (firstT q' L H D) i ⟶
      rationalLE (normalize (ZT.ofNat one) (D*D))
        (qnormSq (evaluate (source C' q' t' J (samplingPrecisionT D)) (centeredVertex J S H i j))) := by
    simpa only [List.map_map,Function.comp_def,fml,Fm.subst_imp,subst_lt,subst_le,subst_rationalLE,
    subst_qnormSq,subst_normalize,ZT.subst,ZT.ofNat,
    subst_evaluate,subst_source,subst_vertex,term,C',q',t',J,L,H,D,S,Δ,J₀,L₀,H₀,D₀,S₀,col,row,
    subst_denominatorT,PrincipalRightGridFormula.subst_firstT,PrincipalTaylorPrescribedAcceptance.subst_resolutionT,
    samplingPrecisionT,subst_strictBinaryLength,PTm.subst_num,PTm.subst_succ,PTm.subst_zero,PTm.subst_add,
    PTm.subst_mul,two,one,Syn.subst_var,v0,v1] using h.subst ρ
  have threshold : Δ ⊢[PRAAx] squaredTolerance one D ≐ normalize (ZT.ofNat one) (D*D) := by
    unfold squaredTolerance
    ipra_congr (normalize (ZT.ofNat (var 0)) (var 1) : PTm 2) with [one_mul one,.eqRefl _]
      using [subst_normalize, ZT.subst, ZT.ofNat]
  refine .impI (.impI (.impI ?_))
  have ix : le (firstT q' L H D) i :: lt j (succ (two*H*S)) :: lt i (succ (num 4*S)) :: Δ
      ⊢[PRAAx] lt i (succ (num 4*S)) := Prf.hyp0.wk.wk
  exact rationalLE_congr threshold.eqSymm.wk.wk.wk (.eqRefl _)
    (((raw.wk.wk.wk.impE ix).impE Prf.hyp1).impE Prf.hyp0)

/-- The margin at a certified vertex and a local source transport of
one half the margin exclude an actual occurrence in the returned split. -/
theorem certified_vertex_excludes_nearby_root (q ordinal J L w i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hk : Γ ⊢[PRAAx] le (num 550) (reportSplitStage q J L)) :
    let D := resolutionT q L (J+num 8)
    let k := reportSplitStage q J L
    let T := entry (block q) ordinal
    let R := roots (sndT T) q (fstT T) J k
    let r := entry R i
    let P := source (sndT T) q (fstT T) J (succ k)
    (Γ ⊢[PRAAx] lt i (length R)) →
    (Γ ⊢[PRAAx] bounded r (succ (anchor J)) one) →
    (Γ ⊢[PRAAx] lower (evaluate (source (sndT T) q (fstT T) J (prescribedStage q J L)) w) one D) →
    (Γ ⊢[PRAAx] distanceBounded (evaluate P w) (evaluate P r) one (two*D)) →
    (Γ ⊢[PRAAx] Fm.bot) := by
  intro D k T R r P live loc cert hnear
  let z := evaluate P r
  have hD : Γ ⊢[PRAAx] le one D := unit_positive _
  have h2D : Γ ⊢[PRAAx] le one (two*D) := Common.one_le_mul _ _ Common.one_le_two hD
  have h4D : Γ ⊢[PRAAx] le one (two*(two*D)) := Common.one_le_mul _ _ Common.one_le_two h2D
  have kk : Γ ⊢[PRAAx] succ k ≐ prescribedStage q J L :=
    (Common.pos_of_one_le (le_trans Common.one_le_two (le_add_right two _))).eqSymm
  have eq : Γ ⊢[PRAAx] evaluate P w ≐ evaluate (source (sndT T) q (fstT T) J (prescribedStage q J L)) w := by
    ipra_congr (evaluate (source (var 0) (var 1) (var 2) (var 3) (var 4)) (var 5) : PTm 6)
      with [.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,kk,.eqRefl _]
  have atVertex := GaussianRationalLowerBounds.lower_congr eq.eqSymm (.eqRefl _) (.eqRefl _) cert
  have atRoot := lower_after_relative_error (evaluate P w) z one D one hD (le_refl _) atVertex
    (distance_congr (.eqRefl _) (.eqRefl _) (one_mul one).eqSymm (.eqRefl _) hnear)
  have residual := listed_root_residual q ordinal J k i (Common.pos_of_one_le hq) ho
    (split_success q ordinal J k hq ho hk) live loc
  have hclock : Γ ⊢[PRAAx] unit (succ k) ≐ num 8*D :=
    (congrAp2 powF kk (.eqRefl two)).eqTrans (sampling_denominator q J L)
  have leClock : Γ ⊢[PRAAx] le (two*(two*D)) (unit (succ k)) := by
    exact le_congr (.eqRefl _) hclock.eqSymm (by ipra_le 4*sl (zero_le D))
  have dz := distance_radius_mono_den h4D leClock
    ((distance_zero_iff z one (unit (succ k)) (unit_positive (succ k))).iffMpr residual)
  have atZero := lower_after_relative_error z qzero one (two*D) one h2D (le_refl _) atRoot
    (distance_congr (.eqRefl _) (.eqRefl _) (one_mul one).eqSymm (.eqRefl _) dz)
  exact (nonzero_of_norm_positive _ (norm_positive _ _ _ (le_refl _) h4D atZero)).impE (.eqRefl _)

open GaussianRationalHorner (canonical canonical_pair canonical_unique)
open GaussianRationalL1 (rawDen raw_den_positive)
open GaussianRationalReciprocal (bound_congr)
open PrincipalRightGridFormula (denominator_positive)
open RationalNormalForm (normalize_well_formed)
open RetainedCrossedRootBin (realCut)
open RetainedHorizontalSelectedDiskScorerCap (nonprincipalRoots subst_nonprincipalRoots)
open RetainedInteriorKernelCoordinates (rootAbscissa coordinate_bounds)
open RetainedInteriorRootSquare (strictInterior)
open RetainedPrincipalMarkedCut (grid_root_represents real_vertex_upper floor_vertex_distance)
open RetainedRectangleRootSelection (crossingBit)
open RetainedRightCrossingSeparation (rightVertexRow right_vertex_row_le)
open RetainedTaylorRightEdgeSplitMargin (vertex_radius)
open RightGridVertexTranslation (vertexNumerator centered_vertex_represents)
open GeneratedExponentTables (subst_block subst_count)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)

/-- The actual floor coordinates of a crossed root strictly to the right
of the report cutoff fall in the certified grid. The same coordinates at
the root's raw denominator retain the source polynomial's disk guard. -/
theorem active_floor_vertex (q ordinal J L S X U r : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hL : Γ ⊢[PRAAx] le one L) (hS : Γ ⊢[PRAAx] le one S) (hX : Γ ⊢[PRAAx] le S (num 4*X))
    (hU : Γ ⊢[PRAAx] le U (S*succ J))
    (hc : Γ ⊢[PRAAx] canonical r) (hit : Γ ⊢[PRAAx] crossingBit J S X U r ≐ one)
    (hi : Γ ⊢[PRAAx] strictInterior J S X U r)
    (bad : Γ ⊢[PRAAx] lt ((num 8*L+one)*rawDen r) ((num 16*L)*rootAbscissa J r)) :
    let H := J+num 8
    let D := resolutionT q L H
    let V := denominatorT q L H D
    let d := rawDen r
    let x := rootAbscissa J r
    let v := rightVertexRow H r
    let i := quo (V*x) d
    let j := quo (V*v) d
    Γ ⊢[PRAAx] le (firstT q L H D) i ⋏ lt i (succ (num 4*V)) ⋏ lt j (succ (two*H*V)) ⋏
      bounded r (succ (anchor J)) one ⋏ distanceBounded r (centeredVertex J V H i j) two V := by
  intro H D V d x v i j
  let w := centeredVertex J d H x v
  have hV := denominator_positive q L H D hq hL (unit_positive _)
  have hd := raw_den_positive (Γ := Γ) r
  have hds := Common.pos_of_one_le hd
  have wide : Γ ⊢[PRAAx] le U (S*H) := le_trans hU
    (mul_le_mul_left S (le_congr (succ_eq_add_one J).eqSymm (.eqRefl _)
      (add_le_add_left J (Common.one_le_succ (num 7)))))
  have active : Γ ⊢[PRAAx] le (firstT q L H D) i := by
    let M := num 8*D*(num 262144*q*pw (H+num 14) two)
    apply Division.le_quo_of_mul_le hds
    change Γ ⊢[PRAAx] le (d*(M*(num 8*L+one))) (M*(num 16*L)*x)
    exact le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left M (le_of_lt bad))
  have small : Γ ⊢[PRAAx] lt i (two*V) :=
    Division.quo_lt_of_lt_mul hds
      (lt_congr (.eqRefl _) (by ipra_ring)
        (Order.mul_lt_mul_left hV (real_vertex_upper J S X U r hS hi)))
  have col : Γ ⊢[PRAAx] lt i (succ (num 4*V)) :=
    lt_of_lt_of_le small (le_trans (by ipra_le 2*sl (zero_le V)) (le_succ_self _))
  have rowAtRoot := right_vertex_row_le J S X U H r hS wide hit
  have row : Γ ⊢[PRAAx] lt j (succ (two*H*V)) := by
    apply Order.lt_succ_of_le
    exact mul_le_cancel_at hds (le_trans (Division.mul_quo_le hds)
      (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left V rowAtRoot)))
  have repr := grid_root_represents J S X U H r hS wide hi hc
  have canon : Γ ⊢[PRAAx] canonical w :=
    canonical_pair _ _ (normalize_well_formed _ _ hd) (normalize_well_formed _ _ hd)
  have read := canonical_unique w r (vertexNumerator J d H x v) d canon hc hd
    (centered_vertex_represents J d H x v hd) repr
  have bounds := coordinate_bounds J S X U H r hS hX wide hi
  have lowerX : Γ ⊢[PRAAx] le d (num 32*x) :=
    le_trans bounds.andE₁ (by ipra_le 28*sl (zero_le x))
  have upperX : Γ ⊢[PRAAx] le x (num 4*d) :=
    le_trans bounds.andE₂.andE₁ (by ipra_le 2*sl (zero_le d))
  have avail := vertex_radius q ordinal J d H x v hq ho hd lowerX upperX rowAtRoot (le_refl _)
  have loc := bound_congr read (.eqRefl _) (.eqRefl _) avail
  exact .andI active (.andI col (.andI row (.andI loc (floor_vertex_distance J V H x v d r hV hd repr))))

open OneSidedReportScaleTerms (reportHT)
open RetainedHorizontalMarkSearch (findMark)
open RetainedLeftBinMask (mask)
open RetainedLeftCommonCharge (chargeBody chargeDenominator)
open RetainedLeftExteriorFold850 (computedBinTable)
open RetainedLeftReportQuotientBound (report_split_stage_paid)
open RetainedLeftWeightedScore (reportBudget reportScoreBody reportScoreData)
open RetainedNonprincipalMarkedGeometry (marked_geometry)
open RetainedRadiusMark (radiusMark)
open RetainedRectangleRootSelection (heightNumerator leftNumerator meshDenominator)
open RetainedSelectedMeshSchedule (reportHeightDivisions reportLeftDivisions)
open QuarticTaylorBudgets (strictBinaryLength_positive)
open GaussianTaylorSplitCore (returned_status returned_roots_canonical)
open GaussianRationalSyntheticDivision (canonical_coefficient_at)
open QuadraticTaylorSplit (horizon splitStage)

/-- Derive the real cutoff from an explicit marked strict-interior geometry
certificate and a local Horner transport callback at the active floor vertex. -/
theorem marked_cut_of_geometry (n₀ y q ordinal S X U : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hcert : let A := entry (block q) ordinal
      Γ ⊢[PRAAx] nonprincipalAt (sndT A) q (fstT A) n₀ y ≐ one) :
    let J := reportJT q y
    let L := reportLT n₀
    let k := reportSplitStage q J L
    let R := nonprincipalRoots q ordinal J k
    let s (x : PTm n) := Syn.shift x
    let i : PTm (n+1) := var 0
    let r := entry (s R) i
    let hit := crossingBit (s J) (s S) (s X) (s U) r ≐ one
    let A := entry (block (s q)) (s ordinal)
    let H := s J+num 8
    let D := resolutionT (s q) (s L) H
    let V := denominatorT (s q) (s L) H D
    let col := quo (V*rootAbscissa (s J) r) (rawDen r)
    let row := quo (V*rightVertexRow H r) (rawDen r)
    let w := centeredVertex (s J) V H col row
    let bad := lt ((num 8*s L+one)*rawDen r) ((num 16*s L)*rootAbscissa (s J) r)
    let Θ := bad :: hit :: lt i (length (s R)) :: Γ.map Fm.shift
    (Γ ⊢[PRAAx] le one S ⋏ le S (num 4*X) ⋏ le U (S*succ J) ⋏
      .all (lt i (length (s R)) ⟶ (hit ⟶ strictInterior (s J) (s S) (s X) (s U) r))) →
    ((Θ ⊢[PRAAx] le one (s q)) →
     (Θ ⊢[PRAAx] lt (s ordinal) (count (s q))) →
     (Θ ⊢[PRAAx] le one (s L)) →
     (Θ ⊢[PRAAx] le one (s S)) →
     (Θ ⊢[PRAAx] le (s S) (num 4*s X)) →
     (Θ ⊢[PRAAx] le (s U) (s S*succ (s J))) →
     (Θ ⊢[PRAAx] canonical r) →
     (Θ ⊢[PRAAx] hit) →
     (Θ ⊢[PRAAx] strictInterior (s J) (s S) (s X) (s U) r) →
     (Θ ⊢[PRAAx] bad) →
     (Θ ⊢[PRAAx] distanceBounded (evaluate (source (sndT A) (s q) (fstT A) (s J)
        (succ (reportSplitStage (s q) (s J) (s L)))) w)
        (evaluate (source (sndT A) (s q) (fstT A) (s J)
          (succ (reportSplitStage (s q) (s J) (s L)))) r) one (two*D))) →
    (Γ ⊢[PRAAx] .all (lt i (length (s R)) ⟶ hit ⟶ realCut (s J) (s L) r)) := by
  intro J L k R s i r hit A H D V col row w bad Θ geom transportAt
  have hL : Γ ⊢[PRAAx] le one L := strictBinaryLength_positive (two*n₀)
  refine .allI (.impI (.impI ?_))
  let Live := lt i (length (s R))
  let Δ := hit :: Live :: Γ.map Fm.shift
  have live : Δ ⊢[PRAAx] Live := Prf.hyp1
  have cross : Δ ⊢[PRAAx] hit := Prf.hyp0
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
  have hq' : Δ ⊢[PRAAx] le one q' := (Order.shift_one_le hq).wk.wk
  have ho' : Δ ⊢[PRAAx] lt o' (count q') := by
    simpa only [q',o',s,Syn.shift,Fm.shift,subst_lt,subst_count] using ho.shift.wk.wk
  have hL' : Δ ⊢[PRAAx] le one L' := (Order.shift_one_le hL).wk.wk
  have hk' := report_split_stage_paid q' J' L' hq' hL'
  have hS' : Δ ⊢[PRAAx] le one (s S) := (Order.shift_one_le geom.andE₁).wk.wk
  have hX' : Δ ⊢[PRAAx] le (s S) (num 4*s X) := by
    simpa only [s,Syn.shift,Fm.shift,subst_le,PTm.subst_mul,PTm.subst_num] using geom.andE₂.andE₁.shift.wk.wk
  have hU' : Δ ⊢[PRAAx] le (s U) (s S*succ J') := by
    simpa only [J',s,Syn.shift,Fm.shift,subst_le,PTm.subst_mul,PTm.subst_succ] using geom.andE₂.andE₂.andE₁.shift.wk.wk
  have strict : Δ ⊢[PRAAx] strictInterior J' (s S) (s X) (s U) r :=
    (geom.andE₂.andE₂.andE₂.allOpen.wk.wk.impE live).impE cross
  have atR : r = entry R' i := congrArg (fun T => entry T i) shR
  have live' : Δ ⊢[PRAAx] lt i (length R') := shR ▸ live
  let C := source (sndT A) q' (fstT A) J' (succ k')
  let B := horizon q' J' (succ k')
  let T := splitStage q' J' k'
  have hc' := returned_roots_canonical C B T
    ((returned_status C B T).eqSymm.eqTrans (split_success q' o' J' k' hq' ho' hk'))
  have hc : Δ ⊢[PRAAx] canonical r := by
    rw [atR]
    exact canonical_coefficient_at R' i hc' live'
  refine (lt_or_le ((num 8*s L+one)*rawDen r) ((num 16*s L)*rootAbscissa (s J) r)).orE (.botE _ ?_) Prf.hyp0
  have failed : bad :: Δ ⊢[PRAAx] bad := Prf.hyp0
  have grid := active_floor_vertex q' o' J' L' (s S) (s X) (s U) r
    hq'.wk ho'.wk hL'.wk hS'.wk hX'.wk hU'.wk hc.wk cross.wk strict.wk failed
  let A₀ := entry (block q) ordinal
  have vtx := active_vertex_lower (fun t : Fin n => var t.succ) (sndT A₀) q (fstT A₀) n₀ y col row hcert
  have hv : bad :: Δ ⊢[PRAAx] lower (evaluate (source (sndT A) q' (fstT A) J' (prescribedStage q' J' L')) w) one D := by
    have raw := ((vtx.wk.wk.wk.impE grid.andE₂.andE₁).impE grid.andE₂.andE₂.andE₁).impE grid.andE₁
    have ctx : (fun f : Fm PTm n => f.subst (fun t => var t.succ)) = Fm.shift := by
      funext f
      rfl
    simpa only [ctx,Δ,A,A₀,w,V,D,H,q',J',L',J,L,prescribedStage,Syn.shift,s,subst_sndT,subst_fstT,subst_entry,subst_block] using raw
  have htransport := transportAt hq'.wk ho'.wk hL'.wk hS'.wk hX'.wk hU'.wk hc.wk cross.wk strict.wk failed
  have loc : bad :: Δ ⊢[PRAAx] bounded (entry R' i) (succ (anchor J')) one := atR ▸ grid.andE₂.andE₂.andE₂.andE₁
  have near : bad :: Δ ⊢[PRAAx] distanceBounded (evaluate C w) (evaluate C (entry R' i)) one (two*D) :=
    atR ▸ htransport
  exact certified_vertex_excludes_nearby_root q' o' J' L' w i hq'.wk ho'.wk hk'.wk live'.wk loc hv near

/-- At the literal nonprincipal report marks the accepted original bit
gives the cutoff once the local Horner transport has been paid. -/
theorem marked_cut_of_certificate_and_transport (n₀ y q ordinal : PTm n)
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
    let A := entry (block (s q)) (s ordinal)
    let P := source (sndT A) (s q) (fstT A) (s J) (succ (s k))
    let H := s J+num 8
    let D := resolutionT (s q) (s L) H
    let V := denominatorT (s q) (s L) H D
    let col := quo (V*rootAbscissa (s J) r) (rawDen r)
    let row := quo (V*rightVertexRow H r) (rawDen r)
    let w := centeredVertex (s J) V H col row
    let bad := lt ((num 8*s L+one)*rawDen r) ((num 16*s L)*rootAbscissa (s J) r)
    (Γ ⊢[PRAAx] .all (lt i (length (s R)) ⟶ hit ⟶ bad ⟶
      distanceBounded (evaluate P w) (evaluate P r) one (two*D))) →
    (Γ ⊢[PRAAx] .all (lt i (length (s R)) ⟶ hit ⟶ realCut (s J) (s L) r)) := by
  intro h J L k R N M lo hi a b S X U s i r hit A P H D V col row w bad transport
  have geom := marked_geometry q ordinal J k y h hq ho
    (report_split_stage_paid q J L hq (strictBinaryLength_positive (two*n₀)))
  refine marked_cut_of_geometry n₀ y q ordinal S X U hq ho hcert geom fun _ _ _ _ _ _ _ cross _ failed => ?_
  have shK : s k = reportSplitStage (s q) (s J) (s L) := by
    simp only [s,Syn.shift,k,PrincipalRightLiteralEulerWindow.subst_reportSplitStage]
  simpa only [P,shK] using ((transport.allOpen.wk.wk.wk.impE Prf.hyp1.wk).impE cross).impE failed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedNonprincipalMarkedCut
