import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedNonprincipalGridTransport
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedNonprincipalCrossedRootCharge
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedReportHarmonicBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedSignedGaussianResidual

/-! The actual nonprincipal crossed residue pays the original native
constant at a common report sampling clock. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedNonprincipalMarkedResidue

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (positive_product qzero)
open GaussianRationalProductWitness (qnormSq_congr)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)
open GeneratedExponentTables (block count)
open NonprincipalReportGridAcceptance (nonprincipalAt)
open OneSidedReportScaleTerms (reportHT reportJT reportLT)
open QuarticTaylorBudgets (strictBinaryLength_positive)
open RationalArgmin (rationalLE_congr)
open RetainedCrossedRootNativeBudget (nativeRootNorm native_norm_of_rounded_width)
open RetainedCrossedRootReportScale (report_smoothing_guards report_dyadic_guards payoff_at_report_width_of_counts)
open RetainedCrossedRootRounding (paidPrecisionAt roundingCostAt residue_fold_dyadic_rounding_at_amplitude
  leadingDenominator leadingNumeratorAt)
open RetainedHorizontalMarkSearch (findMark)
open RetainedHorizontalMarkedResidual (safety_positive)
open RetainedHorizontalSelectedDiskScorerCap (nonprincipalRoots)
open RetainedInteriorCommonMesh (commonDenominator)
open RetainedInteriorRegularRows (cost)
open RetainedKernelNumeratorPolynomial (requiredClock)
open RetainedLeftBinMask (mask)
open RetainedLeftBinWeights (weight_denominator_positive)
open RetainedLeftCommonCharge (chargeBody chargeDenominator)
open RetainedLeftExteriorFold850 (computedBinTable)
open RetainedLeftReportQuotientBound (report_split_stage_paid)
open RetainedLeftWeightedScore (reportBudget reportScoreBody reportScoreData)
open RetainedNonprincipalCrossedRootCharge (nonprincipal_weighted_count_paid)
open RetainedNonprincipalGridTransport (marked_cut_of_certificate)
open RetainedNonprincipalMarkedGeometry (marked_geometry)
open RetainedRadiusMark (radiusMark)
open RetainedRectangleResidueSampling (foldBody foldData residueFold residue_fold_scale)
open RetainedRectangleRootSelection (heightNumerator leftNumerator meshDenominator)
open RetainedReportHarmonicBudget (harmonic_budget_at_report_clock)
open RetainedRightContourKernelError (phaseBudget)
open RetainedScheduledContourResidual (precisionDenominator)
open RetainedScheduledOccurrenceContour (kernelPrecision sampleClock scaleFactor scale_factor_positive)
open RetainedSelectedMeshSchedule (reportHeightDivisions reportLeftDivisions safetyDenominator)
open RetainedSignedGaussianResidual (residues)
open RetainedUniformRootPhaseCaps (capOfRoots)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The crossed residue of the actual nonprincipal report obeys the native
bound once the original bit is accepted and the rounding budget is paid. -/
theorem marked_residue_at_paid_clock (p t n₀ y q ordinal : PTm n)
    (hn : Γ ⊢[PRAAx] le (num 100) n₀) (hy : Γ ⊢[PRAAx] le (num 100) y)
    (hyn : Γ ⊢[PRAAx] le y (two*n₀)) (hq : Γ ⊢[PRAAx] le one q)
    (hqn : Γ ⊢[PRAAx] le q n₀) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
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
    (Γ ⊢[PRAAx] le (paidPrecisionAt (num 8) t q J y h h R) p) →
    (Γ ⊢[PRAAx] nativeRootNorm (residueFold p y h J S X U R) y L) := by
  intro h J L k R N M lo hi a b S X U hp
  have hk := report_split_stage_paid q J L hq (strictBinaryLength_positive (two*n₀))
  have geom := marked_geometry q ordinal J k y h hq ho hk
  have int := geom.andE₂.andE₂.andE₂
  have cut := marked_cut_of_certificate n₀ y q ordinal hq ho hcert
  have count := nonprincipal_weighted_count_paid q ordinal J k h S X U hq ho hk
    geom.andE₁ geom.andE₂.andE₁ geom.andE₂.andE₂.andE₁ int
  have caps := payoff_at_report_width_of_counts p n₀ y q J S X U R hy hyn
    geom.andE₁ geom.andE₂.andE₁ geom.andE₂.andE₂.andE₁ count int cut
  have hh := (report_smoothing_guards y hy).andE₁
  have rounded := residue_fold_dyadic_rounding_at_amplitude (num 8) p t y h q J S X U h R hh hp caps
  have harmonic := harmonic_budget_at_report_clock q n₀ y J hn hy hyn hq hqn
  exact native_norm_of_rounded_width (residueFold p y h J S X U R) t y q J L hy
    (report_dyadic_guards n₀ y hy hyn).andE₁ harmonic rounded


private theorem rounding_at_kernel_precision (R q J y h H V S U : PTm n)
    (hy : Γ ⊢[PRAAx] le one y)
    (hD : Γ ⊢[PRAAx] le (roundingCostAt (num 8) q J y h h R) V) :
    let C := capOfRoots y h J S U R
    let W := safetyDenominator R+commonDenominator R
    let p := kernelPrecision C y h W H V
    Γ ⊢[PRAAx] le (paidPrecisionAt (num 8) zero q J y h h R)
      p := by
  intro C W p
  let costAt := roundingCostAt (num 8) q J y h h R
  have hW : Γ ⊢[PRAAx] le one W := le_trans (safety_positive R) (le_add_right _ _)
  have Bpos : Γ ⊢[PRAAx] le one (phaseBudget y h) :=
    le_trans (BlockChain.one_le_pw' (le_trans hy (le_add_right y h)) (num 3)) (le_add_right _ _)
  have hcost : Γ ⊢[PRAAx] le one (cost y h W) :=
    positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 165)) hW) Bpos
  have h2V : Γ ⊢[PRAAx] le V (two*V) :=
    le_congr (one_mul V) (.eqRefl _) (mul_le_mul_right V Common.one_le_two)
  have lhs : Γ ⊢[PRAAx] le one ((num 4*(H+one))*cost y h W) :=
    positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 3))
      (le_trans (le_refl one) (le_add_left one H))) hcost
  let M := (num 4*(H+one))*cost y h W*(two*V)
  have enough : Γ ⊢[PRAAx] le costAt M :=
    le_trans hD (le_trans h2V (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (two*V) lhs)))
  have fits : Γ ⊢[PRAAx] le (binaryLength costAt) (binaryLength M) := by
    refine .orE (lt_or_le (binaryLength M) (binaryLength costAt)) ?_ Prf.hyp0
    exact .botE _ ((binary_length_minimal costAt (binaryLength M) Prf.hyp0).impE
      (le_trans enough.wk (binary_length_correct (Γ := Γ) M).andE₁.wk))
  have regular : Γ ⊢[PRAAx] le (binaryLength M) p := le_add_right _ _
  exact le_congr (zero_add (binaryLength costAt)).eqSymm (.eqRefl _) (le_trans fits regular)

/-- Preserve the requested residual denominator and pay the literal
nonprincipal rounding cost at the same report precision. -/
def residueReportDenominator (D n₀ y q ordinal : PTm n) : PTm n :=
  let h := reportHT y
  let J := reportJT q y
  let R := nonprincipalRoots q ordinal J (reportSplitStage q J (reportLT n₀))
  succ (D+roundingCostAt (num 8) q J y h h R)

theorem residue_report_denominator_positive (D n₀ y q ordinal : PTm n) :
    Γ ⊢[PRAAx] le one (residueReportDenominator D n₀ y q ordinal) :=
  Common.one_le_succ _

theorem residue_report_denominator_ge (D n₀ y q ordinal : PTm n) :
    Γ ⊢[PRAAx] le D (residueReportDenominator D n₀ y q ordinal) :=
  le_trans (le_add_right _ _) (le_succ_self _)

private theorem native_norm_congr {z w y L : PTm n} (h : Γ ⊢[PRAAx] z ≐ w)
    (bound : Γ ⊢[PRAAx] nativeRootNorm z y L) :
    Γ ⊢[PRAAx] nativeRootNorm w y L :=
  rationalLE_congr (qnormSq_congr h) (.eqRefl _) bound

/-- Refining the original marked mesh preserves the native residue bound,
provided the supplied row clock pays the kernel precision. -/
theorem marked_residue_at_refined_clock (D n₀ y q ordinal H A K : PTm n)
    (hn : Γ ⊢[PRAAx] le (num 100) n₀) (hy : Γ ⊢[PRAAx] le (num 100) y)
    (hyn : Γ ⊢[PRAAx] le y (two*n₀)) (hq : Γ ⊢[PRAAx] le one q)
    (hqn : Γ ⊢[PRAAx] le q n₀) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hA : Γ ⊢[PRAAx] le one A)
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
    let D' := residueReportDenominator D n₀ y q ordinal
    let C := capOfRoots y h J S U R
    let V := precisionDenominator R D'
    let p := kernelPrecision C y h (safetyDenominator R+commonDenominator R) H V
    (Γ ⊢[PRAAx] le p K) →
    (Γ ⊢[PRAAx] nativeRootNorm (residues K y h q ordinal J k (A*S) (A*X) (A*U)) y L) := by
  intro h J L k R N M lo hi a b S X U D' C V p hK
  have scale := residue_fold_scale K y h J S X U R A hA
  refine native_norm_congr scale.eqSymm ?_
  refine (zero_or_succ (length R)).orE ?_ ?_
  · let Δ := (length R ≐ zero) :: Γ
    let F := foldData K y h J S X U R
    have eq : Δ ⊢[PRAAx] residueFold K y h J S X U R ≐ qzero :=
      (GaussianRationalFiniteSum.sum_index_congr foldBody (Prf.hyp0 : Δ ⊢[PRAAx] length R ≐ zero)
        (.eqRefl F)).eqTrans (GaussianRationalFiniteSum.sum_zero foldBody F)
    have den : Δ ⊢[PRAAx] le one (leadingDenominator J*unit zero) :=
      positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 31)) (weight_denominator_positive J))
        (unit_positive zero)
    have empty := GaussianMonicResidualRadius.zero_bounded
      (leadingNumeratorAt (num 8) q J h h*unit zero+leadingDenominator J) (leadingDenominator J*unit zero) den
    have harmonic := harmonic_budget_at_report_clock (Γ := Δ) q n₀ y J hn.wk hy.wk hyn.wk hq.wk hqn.wk
    have pay := native_norm_of_rounded_width qzero zero y q J L hy.wk
      (report_dyadic_guards n₀ y hy.wk hyn.wk).andE₁ harmonic empty
    exact native_norm_congr eq.eqSymm pay
  · have hp := Common.one_le_of_pos (Prf.hyp0 : (length R ≐ succ (pred (length R))) :: Γ
        ⊢[PRAAx] length R ≐ succ (pred (length R)))
    have fit : (length R ≐ succ (pred (length R))) :: Γ
        ⊢[PRAAx] le (roundingCostAt (num 8) q J y h h R) V := by
      have room : (length R ≐ succ (pred (length R))) :: Γ ⊢[PRAAx] le D' V :=
        le_trans (le_congr (one_mul D') (.eqRefl _) (mul_le_mul_right D'
          (positive_product _ _ hp Common.one_le_two))) (le_succ_self _)
      exact le_trans (le_trans (le_add_left _ D) (le_succ_self _)) room
    have hy' := le_trans (Common.one_le_succ (Γ := Γ) (num 99)) hy
    exact marked_residue_at_paid_clock K zero n₀ y q ordinal hn.wk hy.wk hyn.wk hq.wk hqn.wk ho.wk hcert.wk
      (le_trans (rounding_at_kernel_precision R q J y h H V S U hy'.wk fit) hK.wk)

/-- The original refined nonprincipal residue has the native bound at the
same scheduled right-contour clock with the paid denominator. -/
theorem marked_residue_at_common_clock (D n₀ y q ordinal H : PTm n)
    (hn : Γ ⊢[PRAAx] le (num 100) n₀) (hy : Γ ⊢[PRAAx] le (num 100) y)
    (hyn : Γ ⊢[PRAAx] le y (two*n₀)) (hq : Γ ⊢[PRAAx] le one q)
    (hqn : Γ ⊢[PRAAx] le q n₀) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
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
    let D' := residueReportDenominator D n₀ y q ordinal
    let B := binaryLength (y+h)
    let C := capOfRoots y h J S U R
    let V := precisionDenominator R D'
    let p := kernelPrecision C y h (safetyDenominator R+commonDenominator R) H V
    let A := scaleFactor C p B H J y h V R
    let K := sampleClock C p B H J y h V R S
    Γ ⊢[PRAAx] nativeRootNorm (residues K y h q ordinal J k (A*S) (A*X) (A*U)) y L := by
  intro h J L k R N M lo hi a b S X U D' B C V p A K
  have hA := scale_factor_positive (Γ := Γ) C p B H J y h V R
  have hK : Γ ⊢[PRAAx] le p K :=
    le_trans (show Γ ⊢[PRAAx] le p (requiredClock p B (H+two) (A*S)) from le_add_right _ _)
      (le_add_right _ _)
  exact marked_residue_at_refined_clock D n₀ y q ordinal H A K hn hy hyn hq hqn ho hA hcert hK

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedNonprincipalMarkedResidue
