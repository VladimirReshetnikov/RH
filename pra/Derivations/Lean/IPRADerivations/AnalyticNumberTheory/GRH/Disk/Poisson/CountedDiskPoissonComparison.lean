import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Poisson.CountedDiskPoissonMass
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorCenter
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumAdditivity
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalHalfNinthProductLower

/-! # Positive-kernel comparison for the original finite scalar factor sums -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPoissonComparison

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalMetric (bounded subst_bounded qnormSq)
open GaussianRationalHorner (qzero subst_qzero positive_product)
open GaussianRationalDyadicOrbit (rotation rotation_unit)
open CountedDiskRationalOrbitRows (orbit_entry_unit)
open CountedDiskPoissonGeometricError (samples sampleCount subst_samples subst_sampleCount)
open CountedDiskPoissonKernelMean (circle circle_norm)
open CountedDiskPoissonArithmetic (kernel rational_kernel_bounds)
open CountedDiskPoissonMass (kernelData kernelBody kernel_at mass subst_kernelData)
open CountedDiskMercatorSum (seriesSum)
open CountedDiskMercatorPoisson (longData longBody subst_longData)
open CountedDiskMercatorCenter (plainBody plainMean plain_row)
open CountedDiskMercatorRealMean (realMean real_row)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open RationalSupMetric (denominatorOf)
open RationalGaussianRealPart (realBody)
open RationalArithmetic (add negative multiply subst_multiply)
open RationalAlgebra (add_associative add_congr add_commutative swap_tail multiply_congr
  multiply_commutative multiply_add multiply_negative multiply_associative)
open RationalFiniteSum (sum termwiseLE)
open RationalSumLinearity (scaledBody scaled_term sum_homogeneous)
open RationalSumAdditivity (addedBody added_term sum_additive)
open RationalSumConstants (constantBody term_constant sum_constant multiply_one_right)
open RationalArgmin (rationalLE rationalLE_congr)
open GaussianBalancedRadiusSyntax (unit_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

def thirteen : PTm n := fraction (num 13) one

ipra_subst thirteen

theorem deficit_nonnegative (x C : PTm n) (h : Γ ⊢[PRAAx] rationalLE x C) :
    Γ ⊢[PRAAx] GaussianPositiveRealArithmetic.sign (add C (negative x)) := by
  let d := monus (RationalArgmin.left C x) (RationalArgmin.left x C)
  have e := natEq (eq_add_of_le h)
  apply GaussianRationalL1.nonnegative_of_representation _ d _ (RationalArithmetic.product_denominator_positive C x)
  apply GaussianRationalHorner.scalar_congr (.eqRefl _) _ (.eqRefl _)
    (RationalRepresentations.represents_add _ _ _ _ _ _ (RationalRepresentations.represents_self C)
      (RationalRepresentations.represents_negative _ _ _ (RationalRepresentations.represents_self x)))
  apply ZT.derive; simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_neg, ZT.toZ_ofNat]
  unfold d RationalArgmin.left at e ⊢; simp only [ZT.toZ, Q.mk_add, Q.mk_mul, map_add, map_mul] at e ⊢; linear_combination e

private theorem cancel_deficit (a b c : PTm n) (ha : Γ ⊢[PRAAx] RationalNormalForm.wellFormed a) :
    Γ ⊢[PRAAx] add (add a (negative b)) (add b c) ≐ add a c :=
  (add_associative (add a (negative b)) b c).eqSymm.eqTrans
    (add_congr ((swap_tail a (negative b) b).eqTrans (RationalHalfNinthProductLower.add_negative_cancel a b ha))
      (.eqRefl c))

private theorem weight_deficit (x C k : PTm n) (hx : Γ ⊢[PRAAx] rationalLE x C)
    (hk : Γ ⊢[PRAAx] rationalLE k thirteen) :
    Γ ⊢[PRAAx] rationalLE (add (multiply C k) (multiply thirteen x))
      (add (multiply thirteen C) (multiply x k)) := by
  let s := add (multiply k x) (multiply thirteen x)
  have dist (t : PTm n) : Γ ⊢[PRAAx] multiply (add C (negative x)) t ≐ add (multiply t C) (negative (multiply t x)) :=
    (multiply_commutative _ t).eqTrans ((multiply_add t C (negative x)).eqTrans (add_congr (.eqRefl _) (multiply_negative t x)))
  exact rationalLE_congr
    ((add_congr (dist k) (.eqRefl _)).eqTrans ((cancel_deficit _ _ _ (RationalArithmetic.multiply_guard _ _)).eqTrans (add_congr (multiply_commutative k C) (.eqRefl _))))
    ((add_congr (dist thirteen) (add_commutative _ _)).eqTrans ((cancel_deficit _ _ _ (RationalArithmetic.multiply_guard _ _)).eqTrans (add_congr (.eqRefl _) (multiply_commutative k x))))
    (GaussianRationalSyntheticBounds.add_monotone _ _ _ _
      (RationalArithmetic.multiply_monotone (add C (negative x)) k thirteen (deficit_nonnegative x C hx) hk) (RationalArgmin.reflexive s))

def circleBound (S N b Z m C : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ rationalLE
    (fstT (seriesSum (Syn.shift S) (Syn.shift N) (Syn.shift b) (entry (Syn.shift Z) (var 0)))) (Syn.shift C))

ipra_subst circleBound [Syn.subst_shift, Syn.shift_subst]

private theorem inverse_count (m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] multiply (fraction one m) (fraction m one) ≐ fraction one one := by
  have oneP : Γ ⊢[PRAAx] le one (one : PTm n) := le_refl one
  apply RationalFiniteSum.canonical_equal _ _ _ _ _ _
    (RationalArithmetic.multiply_guard _ _) (RationalNormalForm.normalize_well_formed _ _ oneP)
    (RationalRepresentations.represents_multiply _ _ _ _ _ _ (fraction_represents one m hm) (fraction_represents m one oneP))
    (fraction_represents one one oneP) (positive_product _ _ hm oneP) oneP
  apply ZT.derive; simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, Q.mk_one, map_one, _root_.one_mul, _root_.mul_one]

private theorem scale_swap (a b c : PTm n) : Γ ⊢[PRAAx] multiply a (multiply b c) ≐ multiply b (multiply a c) :=
  (multiply_associative a b c).eqSymm.eqTrans
    ((multiply_congr (multiply_commutative a b) (.eqRefl c)).eqTrans (multiply_associative b a c))

/-- The pointwise comparison of the nonnegative deficits sums over the
literal circle. The unweighted average, scalar mass and weighted average
all use the original samples and count. -/
theorem finite_comparison (S N b a T v C : PTm n)
    (hC : Γ ⊢[PRAAx] circleBound S N b (samples a T) (sampleCount a) C)
    (hv : Γ ⊢[PRAAx] bounded v (num 12) one) : Γ ⊢[PRAAx]
    rationalLE
      (add (multiply C (mass (samples a T) v (sampleCount a)))
        (multiply thirteen (plainMean S N b (samples a T) (sampleCount a))))
      (add (multiply thirteen C) (realMean S N b (samples a T) v (sampleCount a))) := by
  let Z := samples a T
  let m := sampleCount a
  let x := kernelData Z v
  let y := longData S N b Z qzero
  let z := longData S N b Z v
  let L := addedBody (scaledBody kernelBody) (scaledBody plainBody)
  let R := addedBody constantBody (realBody longBody)
  let D := pairT (pairT C x) (pairT thirteen y)
  let E := pairT (multiply thirteen C) z
  have rows : Γ ⊢[PRAAx] termwiseLE L R m D E := by
    ipra_enter [hin] with [hV := hv] using [subst_bounded, PTm.subst_num, ConciseIPRA.PTm.subst_zero,
      ConciseIPRA.PTm.subst_succ]
    let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
    let A := Syn.shift a
    let P := Syn.shift T
    let B := Syn.shift S
    let j := Syn.shift N
    let d := Syn.shift b
    let V := Syn.shift v
    let C' := Syn.shift C
    let i : PTm (n+1) := var 0
    let Z' := samples A P
    let ξ := entry Z' i
    have range : Δ ⊢[PRAAx] lt i (sampleCount A) := by
      simpa only [Δ, i, m, A, Syn.shift, subst_sampleCount] using (Prf.hyp0 : Δ ⊢[PRAAx] _)
    have hc : Δ ⊢[PRAAx] rationalLE (fstT (seriesSum B j d ξ)) C' := by
      simpa only [Δ, B, j, d, C', i, ξ, Z', A, P, Syn.shift, subst_samples] using
        hC.allOpen.wk.impE (Prf.hyp0 : Δ ⊢[PRAAx] lt i (Syn.shift m))
    have lhs := (added_term (Γ := Δ) (scaledBody kernelBody) (scaledBody plainBody) i (pairT C' (kernelData Z' V))
      (pairT thirteen (longData B j d Z' qzero))).eqTrans
      (add_congr ((scaled_term kernelBody i C' _).eqTrans (multiply_congr (.eqRefl _) (kernel_at Z' V i)))
        ((scaled_term plainBody i thirteen _).eqTrans (multiply_congr (.eqRefl _) (plain_row B j d Z' qzero i))))
    have rhs := (added_term (Γ := Δ) constantBody (realBody longBody) i (multiply thirteen C') (longData B j d Z' V)).eqTrans
      (add_congr (by rw [term_constant]; exact .eqRefl _) (real_row B j d Z' V i))
    simpa only [Δ, A, P, B, j, d, V, C', i, Z', ξ, Z, L, R, D, E, x, y, z,
      Syn.shift, subst_pairT, subst_kernelData, subst_longData, subst_samples, subst_qzero,
      subst_multiply, subst_thirteen] using
      rationalLE_congr lhs.eqSymm rhs.eqSymm (weight_deficit _ C' _ hc
        (rational_kernel_bounds (circle ξ) V
          (circle_norm ξ (orbit_entry_unit (rotation A P) (sampleCount A) i range (rotation_unit A P)).andE₂) hV).andE₂)
  have c13 : Γ ⊢[PRAAx] RationalNormalForm.wellFormed (multiply thirteen C) := RationalArithmetic.multiply_guard _ _
  let u := fraction one m
  exact rationalLE_congr
    ((multiply_add u _ _).eqTrans (add_congr (scale_swap _ _ _) (scale_swap _ _ _)))
    ((multiply_add u _ _).eqTrans (add_congr ((scale_swap _ _ _).eqTrans
      ((multiply_congr (.eqRefl _) (inverse_count m (unit_positive _))).eqTrans (multiply_one_right _ c13))) (.eqRefl _)))
    (RationalArithmetic.multiply_monotone u _ _
      (GaussianRationalL1.nonnegative_of_representation _ one m (unit_positive _) (fraction_represents _ _ (unit_positive _)))
      (rationalLE_congr
        ((sum_additive (scaledBody kernelBody) (scaledBody plainBody) m (pairT C x) (pairT thirteen y)).eqTrans
          (add_congr (sum_homogeneous _ _ _ _) (sum_homogeneous _ _ _ _)))
        ((sum_additive constantBody (realBody longBody) m (multiply thirteen C) z).eqTrans (add_congr (sum_constant _ _ c13) (.eqRefl _)))
        (RationalFiniteSum.sum_monotone L R m D E rows)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPoissonComparison
