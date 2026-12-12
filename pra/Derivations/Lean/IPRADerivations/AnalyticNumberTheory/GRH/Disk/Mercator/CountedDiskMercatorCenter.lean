import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorRealMean
import IPRADerivations.Analysis.Polynomials.RootFinding.Descent.Monic.GaussianMonicResidualRadius

/-! # Center evaluation of the actual finite factor sum and Poisson weights -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorCenter

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr length)
open GaussianRationalDyadicOrbit (rotation rotation_unit)
open CountedDiskRationalOrbitRows (orbit_entry_unit)
open CountedDiskPoissonGeometricError (samples sampleCount subst_samples subst_sampleCount)
open CountedDiskPoissonKernelMean (query circle circle_norm meanDepth meanOrbitPrecision)
open CountedDiskMercatorPoisson (longData subst_longData longBody)
open CountedDiskMercatorRealMean (realMean real_row original_real_factor_mean)
open CountedDiskMercatorSchedule (slopes denominator outsideRoots)
open GaussianBalancedRadiusSyntax (unit)
open RationalValueBounds (radius radius_congr)
open GaussianRationalHorner (qzero qmul positive_product subst_qzero)
open GaussianRationalSyntheticDivision (qmul_zero_left qmul_zero_right qzero_add)
open GaussianRationalMetric (bounded qnormSq bounded_zero_norm bounded_of_same_denominator)
open GaussianRationalL1 (rawDen raw_den_positive raw_represents)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open ComplexLogarithmRemainder (normSq normSq_zero normSq_eval)
open CountedDiskPoissonArithmetic (kernel kernelNumerator kernelDenominator circleNumerator queryNumerator)
open CountedDiskMercatorSum (seriesSum seriesBody seriesData series_at subst_seriesSum)
open GaussianFiniteLogarithmPolynomial (value sourceTerm source_term_at subst_value)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The exact rational Poisson multiplier at the center is one on the
same circle, including the actual squared-denominator implementation. -/
theorem center_kernel (u : PTm n) (hu : Γ ⊢[PRAAx] qnormSq u ≐ fraction (num 196) one) :
    Γ ⊢[PRAAx] kernel u qzero ≐ fraction one one := by
  let U := circleNumerator u qzero
  let V := queryNumerator u qzero
  let D := kernelDenominator u qzero
  have normV : Γ ⊢[PRAAx] normSq V ≐ zero :=
    bounded_zero_norm _ _ (rawDen u * rawDen (qzero : PTm n)) one
      (positive_product _ _ (raw_den_positive u) (raw_den_positive qzero)) (le_refl one)
      (GaussianRationalSyntheticDivision.rescale_to _ _ _ _ _ (raw_represents qzero) (mul_comm _ _))
      (GaussianMonicResidualRadius.zero_bounded zero one (le_refl one))
  have v := GaussianProductNorm.norm_zero_values V normV
  have den : Γ ⊢[PRAAx] D ≐ normSq U := by
    change Γ ⊢[PRAAx] normSq (GaussianRootAlgebra.sub U V) ≐ normSq U
    apply deriveNat
    simp only [normSq_eval, GaussianRootAlgebra.re_sub, GaussianRootAlgebra.im_sub, v.1, v.2, _root_.sub_zero]
  have numer : Γ ⊢[PRAAx] kernelNumerator u qzero ≐ normSq U :=
    (congrMonus (.eqRefl _) normV).eqTrans (monus_zero _)
  have hD : Γ ⊢[PRAAx] le one D :=
    (CountedDiskPoissonArithmetic.rational_kernel_bounds u qzero hu
      (GaussianMonicResidualRadius.zero_bounded (num 12) one (le_refl one))).andE₁
  apply RationalFiniteSum.canonical_equal _ _ _ _ _ _
    (RationalNormalForm.normalize_well_formed _ _ hD)
    (RationalNormalForm.normalize_well_formed _ _ (le_refl one))
    (fraction_represents _ D hD) (fraction_represents one one (le_refl one)) hD (le_refl one)
  apply ZT.derive
  simp only [ZT.toZ_mul, ZT.toZ_ofNat, natEq (numer.eqTrans den.eqSymm)]
  ring

private theorem mercator_zero (b : PTm n) : Γ ⊢[PRAAx] value b qzero ≐ qzero := by
  have all : Γ ⊢[PRAAx] .all (value (var 0) qzero ≐ qzero) := by
    ipra_qfind [subst_value, subst_qzero]
    · exact GaussianRationalFiniteSum.sum_zero sourceTerm qzero
    · rw [value, value]
      refine (GaussianRationalFiniteSum.sum_succ sourceTerm (var 0) qzero).eqTrans ?_
      rw [source_term_at]
      exact (GaussianRationalSyntheticDivision.qadd_congr Prf.hyp0
        ((GaussianRationalSyntheticDivision.qmul_congr (.eqRefl (GaussianFiniteLogarithmPolynomial.coefficient (var 0)))
          ((GaussianRationalReciprocal.power_succ _ _).eqTrans (qmul_zero_right _))).eqTrans (qmul_zero_right _))).eqTrans
        (qzero_add _ (GaussianRationalHorner.ofGaussian_canonical _ _ (le_refl one)))
  simpa only [Fm.subst_eq, subst_value, subst_qzero, Syn.subst_var, Syn.inst_zero] using all.allE b

theorem factor_sum_at_center (S N b : PTm n) : Γ ⊢[PRAAx] seriesSum S N b qzero ≐ qzero := by
  have all : Γ ⊢[PRAAx] .all (seriesSum (Syn.shift S) (var 0) (Syn.shift b) qzero ≐ qzero) := by
    ipra_qfind [subst_seriesSum, subst_qzero]
    · exact GaussianRationalFiniteSum.sum_zero seriesBody (seriesData S b qzero)
    · refine (GaussianRationalFiniteSum.sum_succ seriesBody (var 0) (seriesData (Syn.shift S) (Syn.shift b) qzero)).eqTrans ?_
      let A := Syn.shift S; let d := Syn.shift b
      have point : ((seriesSum A (var 0) d qzero ≐ qzero) :: Γ.map Fm.shift) ⊢[PRAAx]
          value d (qmul (entry A (var 0)) qzero) ≐ value d qzero := by
        ipra_congr (value (var 0) (var 1) : PTm 2) with [.eqRefl d, qmul_zero_right (entry A (var 0))]
      exact (GaussianRationalSyntheticDivision.qadd_congr Prf.hyp0
        ((series_at A d qzero (var 0)).eqTrans (point.eqTrans (mercator_zero d)))).eqTrans
        (qzero_add _ (GaussianRationalHorner.ofGaussian_canonical _ _ (le_refl one)))
  simpa only [Fm.subst_eq, subst_seriesSum, subst_qzero, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift] using all.allE N

def plainBody : PTm 2 :=
  fstT (seriesSum (fstT (fstT (var 1))) (fstT (sndT (fstT (var 1)))) (sndT (sndT (fstT (var 1))))
    (entry (fstT (sndT (var 1))) (var 0)))

theorem plain_row (S N b Z v i : PTm n) : Γ ⊢[PRAAx]
    RationalFiniteSum.term plainBody i (longData S N b Z v) ≐ fstT (seriesSum S N b (entry Z i)) := by
  simp only [RationalFiniteSum.term, inst2, plainBody, subst_fstT, subst_sndT, subst_seriesSum, subst_entry,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  let d := longData S N b Z v
  have l : Γ ⊢[PRAAx] fstT d ≐ pairT S (pairT N b) := fst_pair _ _
  have r : Γ ⊢[PRAAx] sndT d ≐ pairT Z v := snd_pair _ _
  change Γ ⊢[PRAAx] fstT (seriesSum (fstT (fstT d)) (fstT (sndT (fstT d))) (sndT (sndT (fstT d)))
    (entry (fstT (sndT d)) i)) ≐ _
  ipra_congr (fstT (seriesSum (var 0) (var 1) (var 2) (var 3)) : PTm 4)
    with [l.fstE, l.sndE.fstE, l.sndE.sndE, entry_congr r.fstE (.eqRefl _)]

def plainMean (S N b Z m : PTm n) : PTm n :=
  RationalArithmetic.multiply (fraction one m)
    (RationalFiniteSum.sum plainBody m (longData S N b Z qzero))

theorem center_is_plain (S N b a T : PTm n) : Γ ⊢[PRAAx]
    realMean S N b (samples a T) qzero (sampleCount a) ≐ plainMean S N b (samples a T) (sampleCount a) := by
  refine RationalAlgebra.multiply_congr (.eqRefl _) (RationalFiniteSum.sum_ext _ _ _ _ _ (.allI (.impI ?_)))
  let sh (z : PTm n) := Syn.shift z
  let Δ := lt (var 0) (sh (sampleCount a)) :: Γ.map Fm.shift
  let Z := samples (sh a) (sh T); let ξ := entry Z (var 0)
  have range : Δ ⊢[PRAAx] lt (var 0) (sampleCount (sh a)) := by
    simpa only [Δ, sh, Syn.shift, subst_sampleCount] using (Prf.hyp0 : Δ ⊢[PRAAx] _)
  have read := (real_row (Γ := Δ) (sh S) (sh N) (sh b) Z qzero (var 0)).eqTrans
    ((RationalAlgebra.multiply_congr (.eqRefl _) (center_kernel (circle ξ)
      (circle_norm ξ (orbit_entry_unit (rotation (sh a) (sh T)) (sampleCount (sh a)) (var 0) range
        (rotation_unit (sh a) (sh T))).andE₂))).eqTrans
      ((RationalSumConstants.multiply_one_right _
        (GaussianRationalFiniteSum.sum_canonical (Γ := Δ) seriesBody (sh N) (seriesData (sh S) (sh b) ξ)).andE₂.andE₁).eqTrans
        (plain_row (sh S) (sh N) (sh b) Z qzero (var 0)).eqSymm))
  simpa only [Δ, sh, Z, Syn.shift, subst_longData, subst_samples, subst_qzero] using
    RationalArgmin.rationalEq_congr read.eqSymm (.eqRefl _) (.eqRefl _)

/-- The same circle as the paid scalar Poisson theorem has an
unweighted finite factor average within the requested error of zero. -/
theorem plain_center_error (R U k r : PTm n)
    (hR : Γ ⊢[PRAAx] CountedDiskBlaschkeCount.rootRadii R (length R))
    (hU : Γ ⊢[PRAAx] outsideRoots U) :
    let S := slopes R U
    let N := length R+length U
    let K := k+num 4
    let d := CountedDiskMercatorSum.degree N (denominator U) K
    let C := CountedDiskMercatorSum.polynomial S N d
    let p := CountedDiskPoissonPolynomialError.precision C d K
    Γ ⊢[PRAAx] radius
      (plainMean S N (d+r) (samples (meanDepth d p) (meanOrbitPrecision d p)) (sampleCount (meanDepth d p)))
      (fstT qzero) one (unit k) := by
  intro S N K d C p
  refine radius_congr (center_is_plain _ _ _ _ _) (congrFst (Prf.eqTrans (by
    ipra_congr (seriesSum (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl S, .eqRefl N, .eqRefl (d+r), qmul_zero_left _]
      using [S, N, K, d, query]) (factor_sum_at_center S N (d+r))))
    (.eqRefl _) (.eqRefl _)
    (original_real_factor_mean R U k r qzero hR hU (GaussianMonicResidualRadius.zero_bounded (num 12) one (le_refl one)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorCenter
