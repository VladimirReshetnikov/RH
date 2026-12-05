import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedPrincipalMarkedResidue
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalGridCertificate
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Right.RetainedRightCrossingSeparation
import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.RightGridVertexTranslation

/-! An accepted principal left-grid certificate excludes crossed roots on
the right of the exact report cutoff. -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalMarkedCut

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open CountedDiskPrincipalClearanceGrid (certificate certificate_bit mesh
  reportCertificateBit stored_lower subst_certificate)
open CountedDiskPrincipalSourceClearance (clearanceDenominator)
open CountedDiskPrincipalGridCertificate (leftCertificateBit leftVertexSyntax)
open CountedDiskPrincipalReportMargin (separationPrecision)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedDiskPrincipalTaylorChart (vertexCenter vertexQuery)
open CountedGridResolutionTerm (resolutionT)
open GaussianCoefficientNameBounds (unit)
open OneSidedReportScaleTerms (reportJT reportLT)
open PrincipalRightGridFormula (denominatorT firstT subst_denominatorT subst_firstT)
open PrincipalTaylorPrescribedAcceptance (subst_resolutionT)
open PrincipalTaylorSplit (source)
open RightGridAcceptance (verify_grid_syntax)
open RightGridVertexMargin (liftGrid)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The bounded scan pays the rational source certificate at every active
left vertex, in the same proof context as the grid bit. -/
theorem vertex_certificates (q N y : PTm n)
    (hcert : Γ ⊢[PRAAx] leftCertificateBit q N y ≐ one) :
    let s (t : PTm n) := liftGrid t
    let q' := s q
    let J := reportJT q y
    let L := reportLT N
    let H := J+num 8
    let D := resolutionT q L H
    let S := denominatorT q L H D
    let J' := s J
    let L' := s L
    let H' := J'+num 8
    let V := denominatorT q' L' H' (resolutionT q' L' H')
    let i : PTm (n+2) := var 1
    let j : PTm (n+2) := var 0
    let K := succ (reportSplitStage q' J' L')
    let E := clearanceDenominator q' J' L'
    Γ ⊢[PRAAx] .all (.all
      (lt i (s (succ (num 4*S))) ⟶ lt j (s (succ (two*H*S))) ⟶
        le (s (firstT q L H D)) i ⟶ lt i (two*V) ⟶
        certificate (source q' J' K) (vertexCenter J' V H' j) (vertexQuery V i)
          (mesh q' J' K E) (unit (separationPrecision L')) E)) := by
  intro s q' J L H D S J' L' H' V i j K E
  let X := lt i (s (succ (num 4*S)))
  let Y := lt j (s (succ (two*H*S)))
  let A := le (s (firstT q L H D)) i
  let B := lt i (two*V)
  let Δ := B :: A :: Y :: X :: (Γ.map Fm.shift).map Fm.shift
  have reflected := (verify_grid_syntax (Γ := Γ) q L H D (leftVertexSyntax q J L)).iffMp hcert
  have vertex : Δ ⊢[PRAAx] X ⟶ Y ⟶ A ⟶ B ⟶ reportCertificateBit q' J' L' V H' i j ≐ one :=
    reflected.allOpen.allOpen.wk.wk.wk.wk
  have col : Δ ⊢[PRAAx] X := Prf.hyp0.wk.wk.wk
  have row : Δ ⊢[PRAAx] Y := Prf.hyp0.wk.wk
  have paid := (((vertex.impE col).impE row).impE Prf.hyp1).impE Prf.hyp0
  have result := (certificate_bit (Γ := Δ) (source q' J' K) (vertexCenter J' V H' j)
    (vertexQuery V i) (mesh q' J' K E) (unit (separationPrecision L')) E).iffMp paid
  exact .allI (.allI (.impI (.impI (.impI (.impI result)))))

open ComplexLogarithmRemainder (code scale normSq normSq_code eval_re_code eval_im_code)
open GaussianRootAlgebra (equal equal_of_values re_sub im_sub re_scale im_scale sub)
open GaussianRationalHorner (canonical ofGaussian_represents represents represents_congr represents_rescale)
open GaussianRationalL1 (rawDen raw_den_positive)
open GaussianRationalMetric (bounded distanceBounded qsub qsub_represents bounded_of_same_denominator)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedHorizontalContourGeometry (centered)
open RetainedInteriorKernelCoordinates (centered_root_coordinates)
open RetainedInteriorRootSquare (strictInterior imagPositive imagNegative realPositive realNegative)
open RetainedCrossedRootBin (realCut)
open RetainedRectangleRootSelection (crossingBit)
open RetainedRightCrossingSeparation (rightVertexRow right_vertex_row_le)
open RightGridVertexTranslation (vertexNumerator centered_vertex_represents)

local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

private theorem grid_root_represents (J S X U H r : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hU : Γ ⊢[PRAAx] le U (S*H))
    (hi : Γ ⊢[PRAAx] strictInterior J S X U r)
    (hr : Γ ⊢[PRAAx] canonical r) :
    Γ ⊢[PRAAx] represents r (vertexNumerator J (rawDen r) H
      (RetainedInteriorKernelCoordinates.rootAbscissa J r) (rightVertexRow H r)) (rawDen r) := by
  let d := rawDen r
  let x := RetainedInteriorKernelCoordinates.rootAbscissa J r
  let p := imagPositive r
  let b := imagNegative r
  let v := rightVertexRow H r
  let A := code (⟨x,d*anchor J⟩ : ZT n) (⟨p,b⟩ : ZT n)
  have height : Γ ⊢[PRAAx] le b (d*H+p) :=
    mul_le_cancel_at (Common.pos_of_one_le hS)
      (le_trans (le_of_lt hi.andE₂.andE₂.andE₁) (le_congr (.eqRefl _) (by ipra_ring)
        (add_le_add_right (S*p) (mul_le_mul_right d hU))))
  have ey : Γ ⊢[PRAAx] d*H+p ≐ b+v := eq_add_of_le height
  have ev : Γ ⊢[PRAAx] equal (vertexNumerator J d H x v) A := by
    apply equal_of_values
    · simp only [A,vertexNumerator,eval_re_code]
    · simp only [A,vertexNumerator,eval_im_code]
      simp only [ZT.toZ]
      have h := natEq ey
      ipra_simps
      linear_combination -h
  exact represents_congr (centered_root_coordinates J S X U r hS hi hr)
    (GaussianRootAlgebra.equal_symm ev) (.eqRefl _) (ofGaussian_represents A d (raw_den_positive r))

/-- Rounding both vertex coordinates down gives a Euclidean error at most
two units of the target mesh. -/
theorem floor_vertex_distance (J S H x v d r : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hd : Γ ⊢[PRAAx] le one d)
    (hr : Γ ⊢[PRAAx] represents r (vertexNumerator J d H x v) d) :
    Γ ⊢[PRAAx] distanceBounded r
      (centeredVertex J S H (quo (S*x) d) (quo (S*v) d)) two S := by
  let i := quo (S*x) d
  let j := quo (S*v) d
  let a := rem (S*x) d
  let b := rem (S*v) d
  let w := centeredVertex J S H i j
  let A := vertexNumerator J d H x v
  let B := vertexNumerator J S H i j
  let C := code (ZT.ofNat a) (ZT.ofNat b)
  have divx := div_mod_at (x := S*x) (Common.pos_of_one_le hd)
  have divv := div_mod_at (x := S*v) (Common.pos_of_one_le hd)
  have eq : Γ ⊢[PRAAx] equal C (sub (scale S A) (scale d B)) := by
    apply equal_of_values
    · dsimp only [C,A,B,vertexNumerator]
      simp only [re_sub,re_scale,eval_re_code]
      simp only [ZT.toZ_ofNat]
      simp only [ZT.toZ]
      have h := natEq divx.andE₁
      change 𝔞 (S*x) = 𝔞 (d*i+a) at h
      ipra_simps
      linear_combination -h
    · dsimp only [C,A,B,vertexNumerator]
      simp only [im_sub,im_scale,eval_im_code]
      simp only [ZT.toZ_ofNat]
      simp only [ZT.toZ]
      have h := natEq divv.andE₁
      change 𝔞 (S*v) = 𝔞 (d*j+b) at h
      ipra_simps
      linear_combination -h
  have den := Common.one_le_mul _ _ hd hS
  have rR := represents_rescale r A d S hr
  have wR := represents_congr (.eqRefl w) (GaussianRootAlgebra.equal_refl _)
    (mul_comm S d) (represents_rescale w B S d (centered_vertex_represents J S H i j hS))
  have subrep := qsub_represents r w (scale S A) (scale d B) (d*S) den rR wR
  have dif : Γ ⊢[PRAAx] represents (qsub r w) C (d*S) :=
    represents_congr (.eqRefl _) (GaussianRootAlgebra.equal_symm eq) (.eqRefl _) subrep
  have nrm : Γ ⊢[PRAAx] normSq C ≐ a*a+b*b := by
    apply deriveNat
    dsimp only [C]
    rw [normSq_code]
    simp only [ZT.toZ_ofNat]
    ipra_simps
    ring
  have sq : Γ ⊢[PRAAx] le (normSq C) ((two*d)*(two*d)) := by
    refine le_congr nrm.eqSymm (by ipra_ring) (le_trans
      (add_le_add₂ (sq_le_sq (le_of_lt divx.andE₂)) (sq_le_sq (le_of_lt divv.andE₂)))
      (le_add_right (d*d+d*d) (d*d+d*d)))
  have dist := bounded_of_same_denominator den dif sq
  exact GaussianCoefficientNameBounds.bounded_radius_mono (qsub r w) (two*d) (d*S) two S den hS
    (le_congr (by ipra_ring) (.eqRefl _) (le_refl _)) dist

open CountedDiskPrincipalClearanceGrid (subst_mesh subst_clearanceDenominator)
open GaussianCoefficientNameBounds (subst_unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianRootSchedule (binaryLength subst_binaryLength binary_length_minimal)
open PrincipalTaylorSplit (subst_source)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric)
open GaussianRationalHorner (qadd qmul qzero evaluate)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalTravelScaling (inverse inverse_radius subst_ratio)
open GaussianRationalInvertibleNorm (qmul_roundtrip)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_right canonical_coefficient_at)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalMetric (qsub_canonical)
open CountedDiskRetainedTaylorChart (chartPoint circleRadius)
open CountedDiskPrincipalNormalizedRoots (normalized affine_factor)
open CountedDiskPrincipalTaylorChart (vertex_query_bound vertex_query_readback)

private theorem mappedCenter {m : ℕ} (σ : Fin n → PTm m) (J S H j : PTm n) :
    Syn.subst σ (vertexCenter J S H j) =
      vertexCenter (Syn.subst σ J) (Syn.subst σ S) (Syn.subst σ H) (Syn.subst σ j) := by
  simp only [vertexCenter,QuadraticRightBoxGrid.centeredVertex,subst_pairT,
    RationalIntegerNormalization.subst_normalize,ZT.subst,QuarticTaylorCoefficientProgram.subst_anchor,
    PTm.subst_mul,PTm.subst_succ,PTm.subst_zero]

private theorem mappedQuery {m : ℕ} (σ : Fin n → PTm m) (S i : PTm n) :
    Syn.subst σ (vertexQuery S i) = vertexQuery (Syn.subst σ S) (Syn.subst σ i) := by
  change Syn.subst σ (GaussianRationalTravelScaling.ratio (num 15) (num 8)
      (GaussianRationalHorner.ofGaussian (code ⟨i,two*S⟩ (ZT.ofNat zero)) S)) = _
  change _ = GaussianRationalTravelScaling.ratio (num 15) (num 8)
    (GaussianRationalHorner.ofGaussian (code ⟨Syn.subst σ i,two*Syn.subst σ S⟩ (ZT.ofNat zero)) (Syn.subst σ S))
  simp [subst_ratio, two, ZT.ofNat, ZT.subst]

private theorem mappedStage {m : ℕ} (σ : Fin n → PTm m) (q J L : PTm n) :
    Syn.subst σ (reportSplitStage q J L) =
      reportSplitStage (Syn.subst σ q) (Syn.subst σ J) (Syn.subst σ L) := by
  simp only [reportSplitStage,PrincipalTaylorPrescribedBudget.prescribedStage,PTm.subst_pred,
    PrincipalRightGridFormula.samplingPrecisionT,QuarticTaylorBudgets.subst_strictBinaryLength,
    subst_resolutionT,PTm.subst_add,PTm.subst_num,PTm.subst_succ,PTm.subst_zero]

private theorem mappedSeparation {m : ℕ} (σ : Fin n → PTm m) (L : PTm n) :
    Syn.subst σ (separationPrecision L) = separationPrecision (Syn.subst σ L) := by
  simp only [separationPrecision,PTm.subst_pred,subst_binaryLength,PTm.subst_mul,PTm.subst_num]

/-- Select a pair of vertices in a substituted report context. -/
theorem vertex_certificate_at {m : ℕ} (σ : Fin n → PTm m) (q N y : PTm n) (i j : PTm m)
    (hcert : Γ ⊢[PRAAx] leftCertificateBit q N y ≐ one) :
    let q' := Syn.subst σ q
    let J := Syn.subst σ (reportJT q y)
    let L := Syn.subst σ (reportLT N)
    let H := J+num 8
    let D := resolutionT q' L H
    let S := denominatorT q' L H D
    let K := succ (reportSplitStage q' J L)
    let E := clearanceDenominator q' J L
    Γ.map (fun f => f.subst σ) ⊢[PRAAx] lt i (succ (num 4*S)) ⟶ lt j (succ (two*H*S)) ⟶
      le (firstT q' L H D) i ⟶ lt i (two*S) ⟶
      certificate (source q' J K) (vertexCenter J S H j) (vertexQuery S i)
        (mesh q' J K E) (unit (separationPrecision L)) E := by
  intro q' J L H D S K E
  let ρ : Fin (n+2) → PTm m := Fin.cases j (Fin.cases i σ)
  have term (u : PTm n) : Syn.subst ρ (liftGrid u) = Syn.subst σ u := by
    simp only [liftGrid,Syn.shift,Syn.subst_subst,Syn.subst_var,ρ,Fin.cases_succ]
  have fml (u : Fm PTm n) : (u.shift.shift).subst ρ = u.subst σ := by
    simp only [Fm.shift,Fm.subst_subst,ρ]
    rfl
  have v1 : ρ 1 = i := rfl
  have v0 : ρ 0 = j := rfl
  have h := (vertex_certificates q N y hcert).allOpen.allOpen.subst ρ
  simpa only [List.map_map,Function.comp_def,fml,Fm.subst_imp,subst_lt,subst_le,subst_certificate,
    subst_denominatorT,subst_firstT,subst_resolutionT,subst_source,mappedCenter,mappedQuery,mappedStage,
    subst_mesh,subst_clearanceDenominator,subst_unit,mappedSeparation,term,PTm.subst_mul,PTm.subst_add,
    PTm.subst_num,PTm.subst_succ,PTm.subst_zero,two,one,Syn.subst_var,v0,v1,
    q',J,L,H,D,S,K,E] using h

private theorem chart_root_readback (r c : PTm n) (hr : Γ ⊢[PRAAx] canonical r) :
    Γ ⊢[PRAAx] chartPoint c (normalized r c) ≐ r := by
  have inv : Γ ⊢[PRAAx] qmul circleRadius (inverse (num 15) (num 8)) ≐
      GaussianRationalReciprocal.qone :=
    (qmul_commutative _ _).eqTrans
      (inverse_radius _ _ (Common.one_le_succ (num 14)) (Common.one_le_succ (num 7)))
  exact (qadd_congr (.eqRefl _) (qmul_roundtrip circleRadius (inverse (num 15) (num 8))
    (qsub r c) inv (qsub_canonical r c))).eqTrans (GaussianRationalLinearProduct.add_sub_right c r hr)

private theorem chart_floor_distance (J S H i j r : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hr : Γ ⊢[PRAAx] canonical r)
    (h : Γ ⊢[PRAAx] distanceBounded r (centeredVertex J S H i j) two S) :
    Γ ⊢[PRAAx] distanceBounded (vertexQuery S i) (normalized r (vertexCenter J S H j))
      (num 16) (num 15*S) := by
  let c := vertexCenter J S H j
  let z := vertexQuery S i
  let u := normalized r c
  let t : PTm n := inverse (num 15) (num 8)
  have h15 := Common.one_le_succ (Γ := Γ) (num 14)
  have inv : Γ ⊢[PRAAx] qmul t circleRadius ≐ GaussianRationalReciprocal.qone :=
    inverse_radius _ _ h15 (Common.one_le_succ (num 7))
  have dist := distance_congr (vertex_query_readback J S H i j hS).eqSymm (.eqRefl r)
    (.eqRefl _) (.eqRefl _) (distance_symmetric _ _ _ _ hS h)
  have ht := bounded_product t (qsub (chartPoint c z) r) (num 8) (num 15) two S h15 hS
    (radius_bounded (num 8) (num 15) h15) dist
  have eq := (qmul_congr (.eqRefl t) (affine_factor r c z hr)).eqTrans
    (qmul_roundtrip t circleRadius (qsub z u) inv (qsub_canonical z u))
  exact bound_congr eq (by ipra_ring) (.eqRefl _) ht

open CountedDiskPrincipalBoundaryPhase (chart_query_anchor)
open CountedDiskPrincipalRootSeparation (separation_budget)
open CountedDiskPrincipalSourceClearance (reference_nonzero_of_source_lower)
open CountedDiskPrincipalSplitCenter (report_split_success)
open CountedDiskPrincipalSplitChart (reference_product splitDegree)
open GaussianRationalReconstruction (product)
open GaussianReconstructionRoots (norm_from_distance product_listed_zero)
open GaussianRootSchedule (binary_length_correct)
open PrincipalRightGridFormula (denominator_positive denominator_le_of_active)
open PrincipalScheduledRootResidual (principal_roots_canonical)
open PrincipalTaylorSplit (roots leading status)
open QuadraticTaylorSplit (horizon splitStage)
open RetainedInteriorKernelCoordinates (rootAbscissa)

private theorem real_vertex_upper (J S X U r : PTm n)
    (hS : Γ ⊢[PRAAx] le one S)
    (hi : Γ ⊢[PRAAx] strictInterior J S X U r) :
    Γ ⊢[PRAAx] lt (rootAbscissa J r) (two*rawDen r) := by
  let x := rootAbscissa J r
  let d := rawDen r
  let b := realNegative r
  have order : Γ ⊢[PRAAx] le b (realPositive J r) :=
    mul_le_cancel_at (Common.pos_of_one_le hS)
      (le_trans (le_add_left _ _) (le_of_lt hi.andE₁))
  have upper : Γ ⊢[PRAAx] le (succ x+b) (two*d+b) :=
    le_congr ((congrSucc ((eq_add_of_le order).eqTrans (add_comm b x))).eqTrans (succ_add _ _).eqSymm)
      (.eqRefl _) hi.andE₂.andE₁
  exact le_of_add_le_add_right upper

private theorem sep_den_upper (L : PTm n) (hL : Γ ⊢[PRAAx] le one L) :
    Γ ⊢[PRAAx] le (unit (separationPrecision L)) (num 128*L) := by
  let N := num 128*L
  let k := binaryLength N
  let B := unit (separationPrecision L)
  have tle : Γ ⊢[PRAAx] le two N := by
    dsimp only [N]
    ipra_le 128*sl hL+126
  have kw : Γ ⊢[PRAAx] le (unit one) (unit k) :=
    le_trans (le_congr (Common.pw_one two).eqSymm (.eqRefl _) tle) (binary_length_correct N).andE₁
  have hk := Common.pos_of_one_le (Geometry.HypercubeSplit.exp_le_of_pw_le kw)
  have predlt : Γ ⊢[PRAAx] lt (separationPrecision L) k := le_congr (.eqRefl _) hk.eqSymm (le_refl _)
  exact (lt_or_le N B).orE
    (.botE _ ((binary_length_minimal N (separationPrecision L) predlt.wk).impE (le_of_lt Prf.hyp0))) Prf.hyp0

private theorem grid_mesh_paid (q L H D : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le (num 256*L) (denominatorT q L H D) := by
  let M := num 8*D*(num 262144*q*pw (H+num 14) two)
  have height : Γ ⊢[PRAAx] le two (H+num 14) := by ipra_le sl (zero_le H)+12
  have square : Γ ⊢[PRAAx] le two (pw (H+num 14) two) := by
    have h := Common.mul_le_mul height height
    have eq : Γ ⊢[PRAAx] pw (H+num 14) two ≐ (H+num 14)*(H+num 14) :=
      (pw_succ _ one).eqTrans (congrMul (Common.pw_one _) (.eqRefl _))
    exact le_trans (by ipra_le 2) (le_congr (.eqRefl _) eq.eqSymm h)
  have mult : Γ ⊢[PRAAx] le (num 16) M := by
    have a := Common.mul_le_mul (le_refl (num 8)) hD
    have b := Common.one_le_mul _ _ (Common.one_le_succ (num 262143)) hq
    exact le_congr (by ipra_ring) (.eqRefl _) (Common.mul_le_mul a (Common.mul_le_mul b square))
  change Γ ⊢[PRAAx] le (num 256*L) (M*(num 16*L))
  exact le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right (num 16*L) mult)

private theorem listed_reference_zero (q J L c w k : PTm n)
    (hs : Γ ⊢[PRAAx] status q J (reportSplitStage q J L) ≐ one)
    (live : Γ ⊢[PRAAx] lt k (length (roots q J (reportSplitStage q J L))))
    (hw : Γ ⊢[PRAAx] chartPoint c w ≐ entry (roots q J (reportSplitStage q J L)) k) :
    Γ ⊢[PRAAx] evaluate (CountedDiskPrincipalSplitChart.reference q J (reportSplitStage q J L) c) w ≐ qzero := by
  let t := reportSplitStage q J L
  let R := roots q J t
  let C := source q J (succ t)
  let B := horizon q J (succ t)
  let L' := splitDegree q J t
  have tag := (GaussianTaylorSplitCore.returned_status (Γ := Γ) C B (splitStage q J t)).eqSymm.eqTrans hs
  have cnt : Γ ⊢[PRAAx] length R ≐ L' := GaussianTaylorSplitCore.root_count C B (splitStage q J t) tag
  have move : Γ ⊢[PRAAx] product R L' (chartPoint c w) ≐ product R L' (entry R k) := by
    ipra_congr (product (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl _, .eqRefl _, hw]
  have z := product_listed_zero R L' k (lt_congr (.eqRefl _) cnt live)
  exact (reference_product q J t c w hs).eqTrans
    ((qmul_congr (.eqRefl _) (move.eqTrans z)).eqTrans (qmul_zero_right _))

/-- Clearance at every active left vertex forces the actual crossed root
occurrence to satisfy the prescribed real cutoff. -/
theorem crossed_root_cut (q J L S X U k : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hU : Γ ⊢[PRAAx] le U (S*succ J)) :
    let H := J+num 8
    let D := resolutionT q L H
    let V := denominatorT q L H D
    let K := succ (reportSplitStage q J L)
    let E := clearanceDenominator q J L
    let B := unit (separationPrecision L)
    let R := roots q J (reportSplitStage q J L)
    let r := entry R k
    (Γ ⊢[PRAAx] lt k (length R)) →
    (Γ ⊢[PRAAx] crossingBit J S X U r ≐ one) →
    (Γ ⊢[PRAAx] strictInterior J S X U r) →
    (let Δ := lt ((num 8*L+one)*rawDen r) ((num 16*L)*rootAbscissa J r) :: Γ
     (i j : PTm n) → (Δ ⊢[PRAAx] le (firstT q L H D) i) → (Δ ⊢[PRAAx] lt i (two*V)) →
      (Δ ⊢[PRAAx] le j (two*(H*V))) →
      (Δ ⊢[PRAAx] certificate (source q J K) (vertexCenter J V H j) (vertexQuery V i)
        (mesh q J K E) B E)) →
    (Γ ⊢[PRAAx] realCut J L r) := by
  intro H D V K E B R r live hit interior pay
  let d := rawDen r
  let x := rootAbscissa J r
  let v := rightVertexRow H r
  let i := quo (V*x) d
  let j := quo (V*v) d
  let c := vertexCenter J V H j
  let z := vertexQuery V i
  let u := normalized r c
  let A := lt ((num 8*L+one)*d) ((num 16*L)*x)
  let Δ := A :: Γ
  have reject : Δ ⊢[PRAAx] Fm.bot := by
    have oneL := le_trans (Common.one_le_succ (num 7)) hL
    have oneD : Γ ⊢[PRAAx] le one D := unit_positive _
    have oneV := denominator_positive q L H D hq oneL oneD
    have hd := raw_den_positive (Γ := Γ) r
    have hds := Common.pos_of_one_le hd
    have active : Δ ⊢[PRAAx] le (firstT q L H D) i := by
      let M := num 8*D*(num 262144*q*pw (H+num 14) two)
      apply Division.le_quo_of_mul_le hds.wk
      change Δ ⊢[PRAAx] le (d*(M*(num 8*L+one))) (M*(num 16*L)*x)
      exact le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left M (le_of_lt Prf.hyp0))
    have hl : Γ ⊢[PRAAx] lt i (two*V) :=
      Division.quo_lt_of_lt_mul hds
        (lt_congr (.eqRefl _) (by ipra_ring) (Order.mul_lt_mul_left oneV (real_vertex_upper J S X U r hS interior)))
    have wide : Γ ⊢[PRAAx] le U (S*H) := le_trans hU
      (mul_le_mul_left S (le_congr (succ_eq_add_one J).eqSymm (.eqRefl _) (add_le_add_left J (Common.one_le_succ (num 7)))))
    have hrow : Γ ⊢[PRAAx] le j (two*(H*V)) :=
      mul_le_cancel_at hds (le_trans (Division.mul_quo_le hds)
        (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left V (right_vertex_row_le J S X U H r hS wide hit))))
    have can := canonical_coefficient_at R k (principal_roots_canonical q J L hq hL) live
    have close := floor_vertex_distance J V H x v d r oneV hd (grid_root_represents J S X U H r hS wide interior can)
    have hB : Γ ⊢[PRAAx] le one B := unit_positive _
    have h15 := Common.one_le_succ (Γ := Γ) (num 14)
    have hnear : Γ ⊢[PRAAx] distanceBounded z u one B := by
      refine distance_radius_mono _ _ _ _ _ _ (Common.one_le_mul _ _ h15 oneV) hB ?_
        (chart_floor_distance J V H i j r oneV can close)
      have twice : Γ ⊢[PRAAx] le (two*B) V := le_trans
        (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left two (sep_den_upper L oneL)))
        (grid_mesh_paid q L H D hq oneD)
      ipra_le 8*sl twice+7*sl (zero_le V)
    have h5 := Common.one_le_succ (Γ := Γ) (num 4)
    have bd := norm_from_distance u z one B (num 4) (num 5) hB.wk h5.wk
      (distance_symmetric _ _ _ _ hB hnear).wk
      (vertex_query_bound V i oneV.wk (denominator_le_of_active q L H D i active) (le_of_lt hl).wk)
    have hmin := separation_budget L oneL
    have cap : Δ ⊢[PRAAx] bounded u (num 14) (num 15) := by
      refine bounded_radius_mono _ _ _ _ _ (Common.one_le_mul _ _ hB h5).wk h15.wk ?_ bd
      have enough : Γ ⊢[PRAAx] le (num 8) B :=
        le_trans (by ipra_le 64*sl oneL+56) hmin
      ipra_le 10*sl enough.wk+5
    have inside : Δ ⊢[PRAAx] bounded u one one :=
      bounded_radius_mono _ _ _ _ _ h15.wk (le_refl _) (by ipra_le 1) cap
    have valid := report_split_success q J L hq hL
    have lower := stored_lower q J L V H j z u B oneV.wk (le_refl _) hrow.wk hB.wk cap hnear.wk
      (pay i j active hl.wk hrow.wk)
    have no := reference_nonzero_of_source_lower q J L c u valid.wk
      (chart_query_anchor J V H j u oneV.wk (le_refl _) hrow.wk inside) lower
    exact no.impE (listed_reference_zero q J L c u k valid.wk live.wk (chart_root_readback r c can.wk))
  exact (lt_or_le ((num 8*L+one)*d) ((num 16*L)*x)).orE (.botE _ reject) Prf.hyp0


open OneSidedReportScaleTerms (reportHT)
open PrincipalTaylorPrescribedAgreement (report_length_paid)
open RetainedHorizontalMarkSearch (findMark)
open RetainedLeftBinMask (mask)
open RetainedLeftCommonCharge (chargeBody chargeDenominator)
open RetainedLeftExteriorFold850 (computedBinTable)
open RetainedLeftWeightedScore (reportBudget reportScoreBody reportScoreData)
open RetainedPrincipalLeftBinMark (principalRoots subst_principalRoots)
open RetainedRadiusMark (radiusMark)
open RetainedRectangleRootSelection (heightNumerator leftNumerator meshDenominator)
open RetainedSelectedMeshSchedule (reportHeightDivisions reportLeftDivisions)

/-- The original report certificate bit supplies the cutoff for every
actual crossed occurrence at the report's computed marks. -/
theorem principal_marked_cut_of_certificate (n₀ y q : PTm n)
    (hn : Γ ⊢[PRAAx] le (num 100) n₀) (hq : Γ ⊢[PRAAx] le one q)
    (hcert : Γ ⊢[PRAAx] leftCertificateBit q n₀ y ≐ one) :
    let h := reportHT y
    let J := reportJT q y
    let T := reportLT n₀
    let R := principalRoots q J T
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
    Γ ⊢[PRAAx] .all (lt i (length (s R)) ⟶ (hit ⟶ realCut (s J) (s T) z)) := by
  intro h J T R N M lo hi a b S X U s i z hit
  have clock := report_length_paid (Γ := Γ) n₀ hn
  have geometry := RetainedPrincipalMarkedResidue.principal_marked_geometry q J T y h hq clock
  refine .allI (.impI (.impI ?_))
  let live := lt i (length (s R))
  let Δ := hit :: live :: Γ.map Fm.shift
  let q' := s q
  let J' := s J
  let L' := s T
  let R' := principalRoots q' J' L'
  have sh : s R = R' := by
    simp only [s,Syn.shift,R,R',q',J',L',subst_principalRoots]
  have positive : Δ ⊢[PRAAx] le one q' := (Order.shift_one_le hq).wk.wk
  have large : Δ ⊢[PRAAx] le (num 8) L' := by
    simpa only [L',s,Fm.shift,Syn.shift,subst_le,PTm.subst_num] using clock.shift.wk.wk
  have hs : Δ ⊢[PRAAx] le one (s S) := (Order.shift_one_le geometry.andE₁).wk.wk
  have hu : Δ ⊢[PRAAx] le (s U) (s S*succ J') := by
    simpa only [J',s,Fm.shift,Syn.shift,subst_le,PTm.subst_mul,PTm.subst_succ]
      using geometry.andE₂.andE₂.andE₁.shift.wk.wk
  have vis : Δ ⊢[PRAAx] live := Prf.hyp1
  have cross : Δ ⊢[PRAAx] hit := Prf.hyp0
  have strict : Δ ⊢[PRAAx] strictInterior (s J) (s S) (s X) (s U) z :=
    (geometry.andE₂.andE₂.andE₂.allOpen.wk.wk.impE vis).impE cross
  simp only [live,hit,z,sh] at vis cross strict
  have cut : Δ ⊢[PRAAx] realCut J' L' (entry R' i) := by
    refine crossed_root_cut q' J' L' (s S) (s X) (s U) i positive large hs hu vis cross strict ?_
    intro Δ' col row active isLeft inHeight
    let H := J'+num 8
    let V := denominatorT q' L' H (resolutionT q' L' H)
    have leftLimit : Δ ⊢[PRAAx] le (two*V) (num 4*V) := by ipra_le 2*sl (zero_le V)
    have ix := lt_of_lt_of_le isLeft (le_trans leftLimit.wk (le_succ_self _))
    have jy : Δ' ⊢[PRAAx] lt row (succ (two*H*V)) :=
      Order.lt_succ_of_le (le_congr (.eqRefl _) (mul_assoc two H V).eqSymm inHeight)
    have vertex := vertex_certificate_at (fun t : Fin n => var t.succ) q n₀ y col row hcert
    exact (((vertex.wk.wk.wk.impE ix).impE jy).impE active).impE isLeft
  simpa only [← sh] using cut

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalMarkedCut
