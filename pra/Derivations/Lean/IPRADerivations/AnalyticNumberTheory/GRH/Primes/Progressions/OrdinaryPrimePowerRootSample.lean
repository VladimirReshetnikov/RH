import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightStripSplitMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.PrincipalScheduledRootResidual
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRawPrefixRetiming
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHRootGuardExclusion
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianReconstructionRoots

/-! Connect crossed roots of the principal Taylor split in `rootContext` to retimed evaluations
of the literal pole-corrected Dirichlet prefix `rawCorrected`: at any crossed root `r` with
`Re r ≥ 1/2`, `rawCorrected` at arbitrary sufficiently late clocks `K' ≥ activeWeightClock`,
`P' ≥ activePhaseClock` has modulus at most `1/160`. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrimeBands

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open ComplexLogarithmRemainder (re im)
open CountedDiskPrincipalSplitCenter (report_split_success)
open CountedDiskPrincipalSplitChart (reportSplitStage splitBuffer source_value)
open CountedGridResolutionTerm (majorantT precisionExponentT resolutionT)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono bounded_radius_mono_one)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same norm_from_distance_same)
open GaussianRationalHorner (canonical canonical_pair canonical_unique evaluate positive_product qmul qzero represents)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalReconstruction (product)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianRationalTranslation (evaluate_congr)
open GaussianRootAlgebra (equal_of_values)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianTaylorSplitCore (degree returnedLead returned_product_evaluation returned_status root_count)
open GeneratedVertexNormSamples (principalValue)
open OneSidedReportScaleTerms (reportJT reportLT)
open PrincipalRawPrefixRetiming (corrected_later)
open PrincipalRightGridFormula (samplingPrecisionT)
open PrincipalRightStripSplitMargin (strip_evaluator_data)
open PrincipalTaylorActiveAgreement (sample sampling_denominator quarter_numerator)
open PrincipalTaylorActiveRadius (centered_vertex_quarter_gap)
open PrincipalTaylorCommonCutoff (report_integral_radius_at)
open PrincipalTaylorOuterAgreement (comparisonCost)
open PrincipalTaylorOuterRows (samplingClock)
open PrincipalTaylorPrescribedAgreement (cost_bits report_length_paid workingPrecision)
open PrincipalTaylorPrescribedBudget (activeShell majorantBits majorant_caps prescribedStage prescribed_stage_eq)
open PrincipalTaylorSharedObservation (rawCorrected rowCost)
open PrincipalTaylorSplit (source)
open QuadraticRightBoxGrid (centeredVertex)
open QuadraticTaylorSplit (horizon splitStage)
open QuarticTaylorBudgets (anchor_positive termCountFor)
open QuarticTaylorCoefficientProgram (anchor)
open RationalArithmetic (represents)
open RationalIntegerNormalization (normalize_preserves_value)
open RationalNormalForm (normalize_well_formed)
open RawCharacterCommonTaylorRow (observationClockAtRadius meshPrecisionAtRadius)
open RawCharacterPrunedSampling (inputPrecision shortCutoff)
open RawCharacterRealWeightAgreement (rawClock)
open RetainedInteriorKernelCoordinates (rootAbscissa)
open RetainedInteriorRootSquare (imagNegative imagPositive realNegative realPositive strictInterior)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open RetainedPrincipalLeftBinMark (principalRoots subst_principalRoots)
open RetainedRectangleRootSelection (crossingBit crossing_bit_iff)
open RetainedRightCrossingSeparation (rightVertexRow right_vertex_row_le)
open RetainedWideVertexAgreement (query_eq_vertex)
open RHRootGuardExclusion (rectS rectU rectX rect_geometry rootContext root_interior roots)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-- A crossed interior root equals the centered grid vertex with coordinates
`(rootAbscissa J r, rightVertexRow H r)` over raw denominator `rawDen r`. -/
theorem root_vertex_eq (J S X U H r : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hU : Γ ⊢[PRAAx] le U (S*H))
    (hi : Γ ⊢[PRAAx] strictInterior J S X U r)
    (hit : Γ ⊢[PRAAx] crossingBit J S X U r ≐ one)
    (can : Γ ⊢[PRAAx] canonical r) :
    Γ ⊢[PRAAx] centeredVertex J (rawDen r) H (rootAbscissa J r) (rightVertexRow H r) ≐ r := by
  let d := rawDen r
  let a := rootAbscissa J r
  let j := rightVertexRow H r
  have hd : Γ ⊢[PRAAx] le one d := raw_den_positive r
  have hre : Γ ⊢[PRAAx] le (realNegative r) (realPositive J r) :=
    mul_le_cancel_at (Common.pos_of_one_le hS) (le_trans (le_add_left _ _) (le_of_lt hi.andE₁))
  have ex := eq_add_of_le hre
  have hbit := ((crossing_bit_iff (Γ := Γ) J S X U r).iffMp hit).andE₂.andE₂.andE₁
  have him : Γ ⊢[PRAAx] le (imagNegative r) (d*H+imagPositive r) :=
    mul_le_cancel_at (Common.pos_of_one_le hS)
      (le_trans hbit (le_congr (.eqRefl _)
        (by dsimp only [d, imagPositive]; ipra_ring) (add_le_add_right _ (mul_le_mul_right d hU))))
  have ej : Γ ⊢[PRAAx] j+imagNegative r ≐ d*H+imagPositive r :=
    (add_comm j _).eqTrans (eq_add_of_le him).eqSymm
  let w := centeredVertex J d H a j
  let x : ZT n := ⟨a,d*anchor J⟩
  let y : ZT n := ⟨j,d*H⟩
  have cw : Γ ⊢[PRAAx] canonical w :=
    canonical_pair _ _ (normalize_well_formed x d hd) (normalize_well_formed y d hd)
  have cx : Γ ⊢[PRAAx] ZT.eq x (re (rawGaussian r)) := by
    have h := natEq ex
    apply ZT.derive
    change 𝔞 a - 𝔞(d*anchor J) = 𝔞((re (rawGaussian r)).pos) - 𝔞(realNegative r)
    dsimp only [a, rootAbscissa, realPositive, realNegative] at h ⊢
    ipra_simps
    linear_combination -h
  have cy : Γ ⊢[PRAAx] ZT.eq y (im (rawGaussian r)) := by
    have h := natEq ej
    apply ZT.derive
    change 𝔞 j - 𝔞(d*H) = 𝔞(imagPositive r) - 𝔞(imagNegative r)
    ipra_simps
    linear_combination h
  have hx : Γ ⊢[PRAAx] RationalArithmetic.represents (fstT w) (re (rawGaussian r)) d :=
    GaussianRationalHorner.scalar_congr (fst_pair _ _).eqSymm cx (.eqRefl _) (normalize_preserves_value x d hd)
  have hy : Γ ⊢[PRAAx] RationalArithmetic.represents (sndT w) (im (rawGaussian r)) d :=
    GaussianRationalHorner.scalar_congr (snd_pair _ _).eqSymm cy (.eqRefl _) (normalize_preserves_value y d hd)
  exact canonical_unique w r (rawGaussian r) d cw can hd (.andI hx hy) (raw_represents r)

/-- Evaluating the principal split polynomial buffer at any entry of `principalRoots q J L` yields zero. -/
theorem split_buffer_at_root (q J L i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (live : Γ ⊢[PRAAx] lt i (length (principalRoots q J L))) :
    Γ ⊢[PRAAx] evaluate (splitBuffer q J (reportSplitStage q J L)) (entry (principalRoots q J L) i) ≐ qzero := by
  let t := reportSplitStage q J L
  let P := source q J (succ t)
  let B := horizon q J (succ t)
  let k := splitStage q J t
  let R := principalRoots q J L
  let r := entry R i
  have ok : Γ ⊢[PRAAx] GaussianTaylorSplitCore.status P B ≐ one :=
    (returned_status (Γ := Γ) P B k).eqSymm.eqTrans (report_split_success q J L hq hL)
  have count : Γ ⊢[PRAAx] length R ≐ degree P B := root_count P B k ok
  have e : Γ ⊢[PRAAx] product R (degree P B) r ≐ product R (length R) r := by
    ipra_congr (product (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl R, count.eqSymm, .eqRefl r]
  have prod0 := GaussianReconstructionRoots.product_listed_zero (Γ := Γ) R (length R) i live
  exact (returned_product_evaluation P B k r ok).eqTrans
    ((qmul_congr (.eqRefl _) (e.eqTrans prod0)).eqTrans (qmul_zero_right _))

/-- The Jensen resolution `resolutionT q L (J + 8)` is at least `1024`. -/
theorem resolution_large (q J L : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (num 1024) (resolutionT q L (J+num 8)) := by
  let E := precisionExponentT q L (J+num 8)
  let B := majorantBits q J
  have hT : Γ ⊢[PRAAx] le one (num 13+num 11*binaryLength (num 128*L)) := by ipra_le!
  have large : Γ ⊢[PRAAx] le (num 18) E :=
    le_trans (majorant_caps q J hq).andE₁ (le_congr (Common.mul_one_right B) (.eqRefl _) (mul_le_mul_left B hT))
  have h10 : Γ ⊢[PRAAx] le (num 10) (succ E) := by ipra_le! with [large]
  exact le_congr (pw_numeral 2 10) (.eqRefl _) (unit_monotone h10)

/-- At a crossed interior root with `Re r ≥ 1/2`, the prescribed active sample has modulus at
most `9 / (16 * D)` and its centered query has radius at most `anchor J`. -/
theorem active_sample_at_root (q J L S X U H i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hU : Γ ⊢[PRAAx] le U (S*H)) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (live : Γ ⊢[PRAAx] lt i (length (principalRoots q J L)))
    (can : Γ ⊢[PRAAx] canonical (entry (principalRoots q J L) i))
    (hit : Γ ⊢[PRAAx] crossingBit J S X U (entry (principalRoots q J L) i) ≐ one)
    (hi : Γ ⊢[PRAAx] strictInterior J S X U (entry (principalRoots q J L) i))
    (hlo : Γ ⊢[PRAAx] le (rawDen (entry (principalRoots q J L) i)) (two*rootAbscissa J (entry (principalRoots q J L) i))) :
    let r := entry (principalRoots q J L) i
    let d := rawDen r
    let a := rootAbscissa J r
    let j := rightVertexRow H r
    let z := centeredQuery J a d j (d*H) d
    let D := resolutionT q L (J+num 8)
    Γ ⊢[PRAAx] bounded (PrincipalTaylorActiveAgreement.sample q J L a d j (d*H) d z) (num 9) (num 16*D) ⋏
      bounded z (anchor J) one := by
  intro r d a j z D
  let t := reportSplitStage q J L
  let w := centeredVertex J d H a j
  have hd : Γ ⊢[PRAAx] le one d := raw_den_positive r
  have hre : Γ ⊢[PRAAx] le (realNegative r) (realPositive J r) :=
    mul_le_cancel_at (Common.pos_of_one_le hS) (le_trans (le_add_left _ _) (le_of_lt hi.andE₁))
  have ex := eq_add_of_le hre
  have hr : Γ ⊢[PRAAx] le a (num 4*d) := by
    have hlt : Γ ⊢[PRAAx] lt (realNegative r+a) (two*d+realNegative r) :=
      lt_congr ex (.eqRefl _) hi.andE₂.andE₁
    have hd0 := zero_le (Γ := Γ) d
    ipra_le sl hlt + 2 * sl hd0 + 1
  have hj : Γ ⊢[PRAAx] le j (two*(d*H)) := right_vertex_row_le J S X U H r hS hU hit
  have ord := le_congr (.eqRefl _) (congrMul (.eqRefl two) (mul_comm d H)) hj
  have hw := centered_vertex_quarter_gap J d H a j hd hlo hr ord hH
  have zw : Γ ⊢[PRAAx] z ≐ w := query_eq_vertex J d H a j hd
  have hz := bound_congr zw.eqSymm (quarter_numerator J) (.eqRefl _) hw
  have sourceClose := PrincipalTaylorActiveAgreement.against_prescribed q J L a d j (d*H) d hq hL hd hd hz
  have disk := report_integral_radius_at 3 J z hz
  have room := bounded_radius_mono_one (le_succ_self (anchor J)) disk
  have native := PrincipalTaylorSplitValueError.scheduled_error q J t z (report_split_success q J L hq hL) room
  have native' := distance_congr (source_value q J L z) (.eqRefl _) (.eqRefl _) (.eqRefl _) native
  have prec := PrincipalRawRightStripReport.original_precision q J L hq
  have stage : Γ ⊢[PRAAx] succ t ≐ prescribedStage q J L :=
    (Common.pos_of_one_le (le_trans (Common.one_le_succ (num 6)) prec.andE₁)).eqSymm
  have unitEq : Γ ⊢[PRAAx] unit (succ t) ≐ num 8*D :=
    (congrAp2 powF stage (.eqRefl two)).eqTrans (sampling_denominator q J L)
  have hT : Γ ⊢[PRAAx] le one (num 16*D) :=
    positive_product (num 16) D (Common.one_le_succ (num 15)) (unit_positive _)
  have split : Γ ⊢[PRAAx] distanceBounded
      (principalValue q J (prescribedStage q J L) z)
      (evaluate (splitBuffer q J t) z) two (num 16*D) :=
    distance_radius_mono _ _ _ _ _ _ (unit_positive _) hT
      (le_congr (by ipra_ring) (congrMul (.eqRefl two) unitEq.eqSymm) (le_refl (two*(num 8*D)))) native'
  have combined := distance_triangle_same _ _ _ (num 7) two (num 16*D) hT sourceClose split
  have evalZero : Γ ⊢[PRAAx] evaluate (splitBuffer q J t) z ≐ qzero :=
    (evaluate_congr (.eqRefl _) (zw.eqTrans (root_vertex_eq J S X U H r hS hU hi hit can))).eqTrans
      (split_buffer_at_root q J L i hq hL live)
  have toZero := distance_congr (.eqRefl _) evalZero (by ipra_ring : Γ ⊢[PRAAx] num 7+two ≐ num 9) (.eqRefl _) combined
  exact .andI ((GaussianReconstructionRoots.distance_zero_iff _ _ _ hT).iffMp toZero) disk

/-- The cutoff used by `PrincipalTaylorActiveAgreement.sample`. -/
def activeCutoff (q J L : PTm n) : PTm n :=
  let k := prescribedStage q J L
  shortCutoff q (activeShell q J (workingPrecision q J k) k)

/-- The phase clock used by `PrincipalTaylorActiveAgreement.sample`. -/
def activePhaseClock (q J L : PTm n) : PTm n :=
  let k := prescribedStage q J L
  inputPrecision (workingPrecision q J k) (activeCutoff q J L)

/-- The weight clock used by `PrincipalTaylorActiveAgreement.sample` for denominator `b`. -/
def activeWeightClock (q J L b : PTm n) : PTm n :=
  let k := prescribedStage q J L
  let t := activeShell q J (workingPrecision q J k) k
  samplingClock q J k (binaryLength q+two*t) (activePhaseClock q J L) b

private theorem active_phase_le_weight (q J L b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le (activePhaseClock q J L) (activeWeightClock q J L b) := by
  let k := prescribedStage q J L
  let t := activeShell q J (workingPrecision q J k) k
  let p := activePhaseClock q J L
  let u := observationClockAtRadius p (binaryLength q+two*t) (anchor J) (termCountFor q J k)
  have small : Γ ⊢[PRAAx] le p u :=
    le_trans (le_add_right p _) (le_add_right (meshPrecisionAtRadius p (binaryLength q+two*t) (anchor J)) _)
  have mid : Γ ⊢[PRAAx] le u (u*b) := le_congr (Common.mul_one_right u) (.eqRefl _) (mul_le_mul_left u hb)
  exact le_trans small (le_trans mid (le_trans (le_succ_self _) (le_add_right _ _)))

/-- Retiming `PrincipalTaylorActiveAgreement.sample` to any later weight clock `K' ≥ activeWeightClock`
and phase clock `P' ≥ activePhaseClock` keeps the modulus at most `1/160`. -/
theorem retimed_root_sample_bound (q J L S X U H i K' P' : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hU : Γ ⊢[PRAAx] le U (S*H)) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (live : Γ ⊢[PRAAx] lt i (length (principalRoots q J L)))
    (can : Γ ⊢[PRAAx] canonical (entry (principalRoots q J L) i))
    (hit : Γ ⊢[PRAAx] crossingBit J S X U (entry (principalRoots q J L) i) ≐ one)
    (hi : Γ ⊢[PRAAx] strictInterior J S X U (entry (principalRoots q J L) i))
    (hlo : Γ ⊢[PRAAx] le (rawDen (entry (principalRoots q J L) i)) (two*rootAbscissa J (entry (principalRoots q J L) i)))
    (hK' : Γ ⊢[PRAAx] le (activeWeightClock q J L (rawDen (entry (principalRoots q J L) i))) K')
    (hP' : Γ ⊢[PRAAx] le (activePhaseClock q J L) P') :
    let r := entry (principalRoots q J L) i
    let d := rawDen r
    let a := rootAbscissa J r
    let j := rightVertexRow H r
    let z := centeredQuery J a d j (d*H) d
    Γ ⊢[PRAAx] bounded (rawCorrected (activeCutoff q J L) q K' P' a d j (d*H) d (anchor J) z) one (num 160) := by
  intro r d a j z
  let N := activeCutoff q J L
  let P₀ := activePhaseClock q J L
  let K₀ := activeWeightClock q J L d
  let A := anchor J
  let D := resolutionT q L (J+num 8)
  let k := prescribedStage q J L
  let C := comparisonCost q A
  have hd : Γ ⊢[PRAAx] le one d := raw_den_positive r
  have hN : Γ ⊢[PRAAx] le one N := Common.one_le_mul _ _ hq (unit_positive _)
  have base := active_sample_at_root q J L S X U H i hq hL hS hU hH live can hit hi hlo
  have retimed := corrected_later N q K₀ K' P₀ P' a d j (d*H) d A z A hq hN hd hd
    base.andE₂ (active_phase_le_weight q J L d hd) hK' hP'
  have hD : Γ ⊢[PRAAx] le one D := unit_positive _
  have h16D : Γ ⊢[PRAAx] le one (num 16*D) :=
    positive_product (num 16) D (Common.one_le_succ (num 15)) hD
  have hP0_eq : Γ ⊢[PRAAx] unit P₀ ≐ (unit k*unit (binaryLength C))*unit (binaryLength N) :=
    (pw_add two (k+binaryLength C) (binaryLength N)).eqTrans (congrMul (pw_add two k (binaryLength C)) (.eqRefl _))
  have hC_ge : Γ ⊢[PRAAx] le (num 15*(monus A one+A+one)) C := by
    unfold C comparisonCost PrincipalTaylorOuterAgreement.prefixCost
    ipra_le!
  have hUnitPay : Γ ⊢[PRAAx] le (num 15*(monus A one+A+one)*(num 8*D)*N) (unit P₀) := by
    have p1 := mul_le_mul_right (num 8*D) hC_ge
    have p2 := le_congr (.eqRefl _) (congrMul (.eqRefl C) (sampling_denominator q J L).eqSymm) p1
    have p2' : Γ ⊢[PRAAx] le (num 15*(monus A one+A+one)*(num 8*D)) (unit k*unit (binaryLength C)) :=
      le_trans (le_congr (.eqRefl _) (mul_comm C (unit k)) p2)
        (mul_le_mul_left (unit k) (binary_length_correct (Γ := Γ) C).andE₁)
    have p3 := LeanProofs.IPRA.AnalyticNumberTheory.PhiLower.le_mul_mono p2' (binary_length_correct (Γ := Γ) N).andE₁
    exact le_congr (.eqRefl _) hP0_eq.eqSymm p3
  have hPay : Γ ⊢[PRAAx] le (rowCost N A A (num 4)*(num 16*D)) (one*unit P₀) := by
    refine le_trans ?_ (le_congr (.eqRefl _) (one_mul (unit P₀)).eqSymm hUnitPay)
    unfold rowCost
    ipra_le 56 * 𝔞 (monus A one+A+one) * 𝔞 D * sl (zero_le N)
  have near := distance_radius_mono _ _ _ _ one (num 16*D) (unit_positive P₀) h16D hPay retimed
  have normBig := norm_from_distance_same h16D near base.andE₁
  have hRes := resolution_large q J L hq
  exact bounded_radius_mono _ (one+num 9) (num 16*D) one (num 160) h16D (Common.one_le_succ (num 159))
    (by ipra_le 16 * sl hRes + 14784) normBig

/-- Inside `rootContext Γ n₀ y one` (with `100 ≤ n₀`), any retimed evaluation of `rawCorrected`
at the crossed root `r` has modulus at most `1/160`. -/
theorem rootContext_retimed_sample_bound (n₀ y : PTm n) (K' P' : PTm (n+1))
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀)
    (hK' : rootContext Γ n₀ y one ⊢[PRAAx] le (activeWeightClock one (Syn.shift (reportJT one y)) (Syn.shift (reportLT n₀))
      (rawDen (entry (Syn.shift (roots n₀ y one)) (var 0)))) K')
    (hP' : rootContext Γ n₀ y one ⊢[PRAAx] le (activePhaseClock one (Syn.shift (reportJT one y)) (Syn.shift (reportLT n₀))) P') :
    let J := Syn.shift (reportJT one y)
    let L := Syn.shift (reportLT n₀)
    let H := succ J
    let r := entry (Syn.shift (roots n₀ y one)) (var 0)
    let d := rawDen r
    let a := rootAbscissa J r
    let j := rightVertexRow H r
    let z := centeredQuery J a d j (d*H) d
    rootContext Γ n₀ y one ⊢[PRAAx] bounded (rawCorrected (activeCutoff one J L) one K' P' a d j (d*H) d (anchor J) z) one (num 160) := by
  intro J L H r d a j z
  let Δ := rootContext Γ n₀ y one
  let S := Syn.shift (rectS n₀ y one)
  let X := Syn.shift (rectX n₀ y one)
  let U := Syn.shift (rectU n₀ y one)
  have hL : Δ ⊢[PRAAx] le (num 8) L := by
    have h0 : Δ ⊢[PRAAx] _ := (report_length_paid n₀ hn₀).shift.wk.wk.wk
    simpa only [Δ, L, Fm.shift, Syn.shift, subst_le, PTm.subst_num] using h0
  let geom₀ := rect_geometry (Γ := Γ) n₀ y one hn₀ (le_refl one)
  have hS : Δ ⊢[PRAAx] le one S := by
    have h0 : Δ ⊢[PRAAx] _ := geom₀.andE₁.shift.wk.wk.wk
    simpa only [Δ, S, Fm.shift, Syn.shift, subst_le, one,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using h0
  have hU : Δ ⊢[PRAAx] le U (S*H) := by
    have h0 : Δ ⊢[PRAAx] _ := geom₀.andE₂.andE₂.shift.wk.wk.wk
    simpa only [Δ, S, U, H, J, Fm.shift, Syn.shift, subst_le,
      PTm.subst_mul, ConciseIPRA.PTm.subst_succ] using h0
  have hH : Δ ⊢[PRAAx] le H (J+num 8) := by
    dsimp only [H]
    ipra_le!
  have hR_eq : Syn.shift (roots n₀ y one) = principalRoots one J L := by
    dsimp only [roots, J, L]
    rw [Syn.shift, subst_principalRoots]
    simp only [one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]; rfl
  have live₀ : Δ ⊢[PRAAx] lt (var 0) (length (Syn.shift (roots n₀ y one))) := Prf.hyp2
  have hit₀ : Δ ⊢[PRAAx] crossingBit J S X U r ≐ one := Prf.hyp1
  have hi₀ : Δ ⊢[PRAAx] strictInterior J S X U r :=
    root_interior (Γ := Γ) n₀ y one hn₀ (le_refl one)
  have hlo₀ : Δ ⊢[PRAAx] le d (two*a) := by
    have hlt : Δ ⊢[PRAAx] lt ((num 8*L+one)*d) (num 16*L*a) := Prf.hyp0
    ipra_cases (lt_or_le d (two*a)) as [ok,bad] with [hlt]
    · exact le_of_lt ok
    · refine .botE _ (not_succ_le_self zero _ ?_)
      ipra_le sl hlt + 8 * sl (zero_le L) * sl bad + sl (zero_le d)
  have can₀ : Δ ⊢[PRAAx] canonical r := by
    have hc := GaussianRationalSyntheticDivision.canonical_coefficient_at (principalRoots one J L) (var 0)
      (PrincipalScheduledRootResidual.principal_roots_canonical one J L (le_refl one) hL)
      (by rw [← hR_eq]; exact live₀)
    simpa only [r, ← hR_eq] using hc
  have main := retimed_root_sample_bound one J L S X U H (var 0) K' P' (le_refl one) hL hS hU hH
    (by rw [← hR_eq]; exact live₀) (by simpa only [← hR_eq] using can₀)
    (by simpa only [← hR_eq] using hit₀) (by simpa only [← hR_eq] using hi₀)
    (by simpa only [← hR_eq] using hlo₀) (by simpa only [← hR_eq] using hK') hP'
  simpa only [← hR_eq] using main

#print axioms root_vertex_eq
#print axioms split_buffer_at_root
#print axioms resolution_large
#print axioms active_sample_at_root
#print axioms retimed_root_sample_bound
#print axioms rootContext_retimed_sample_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrimeBands
