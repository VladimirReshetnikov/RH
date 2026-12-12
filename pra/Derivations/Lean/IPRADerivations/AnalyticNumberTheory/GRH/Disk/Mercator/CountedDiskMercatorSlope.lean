import IPRADerivations.Analysis.Logarithm.FiniteSeries.MercatorEuler
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorRadialStep
import IPRADerivations.Analysis.RationalArithmetic.Norms.PolynomialNorms.GaussianNormFiberDivisibility

/-! # Reciprocal comparison for the literal finite Mercator slope -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorSlope

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr length)
open GaussianRationalHorner (canonical qadd qmul qzero horner horner_succ hornerF qmul_canonical)
open GaussianRationalSyntheticDivision (qone qone_canonical qzero_add qmul_zero_right qmul_congr qadd_congr
  qsub_congr qadd_sub_cancel quotient quotient_length quotient_recurrence)
open GaussianRationalMetric (bounded qnegative qnegative_canonical qsub)
open GaussianRationalReciprocal (normNumerator reciprocal reciprocal_identity power power_succ bounded_power
  bounded_negative bound_congr bounded_product)
open GaussianRationalLowerBounds (lower reciprocal_identity_of_lower inverse_bound)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalOrbitMoments (powerBody powerSum telescope)
open GaussianRationalFirstOrderPolynomial (slope slope_canonical)
open GaussianFiniteLogarithmPolynomial (polynomial coefficient coefficient_canonical polynomial_positive_coefficient)
open GaussianRationalMatrixFiniteSums (minusOne negative_as_minusOne)
open GaussianReciprocalHorner (qmul_one_right qmul_associative qadd_commutative)
open GaussianRationalRoundedPower (multiplication_difference)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianNormFiberDivisibility (multiply_inverse_cancel)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem slope_zero (d : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] slope (polynomial d) qzero d ≐ qone := by
  let C := polynomial d; let Q := quotient C qzero d; let j := pred d
  have hds := Common.pos_of_one_le hd
  have e : Γ ⊢[PRAAx] entry C j ≐ qone :=
    (entry_congr (.eqRefl _)
      ((congrMonus hds (.eqRefl _)).eqTrans ((succ_monus_succ j zero).eqTrans (monus_zero j))).eqSymm).eqTrans
      ((polynomial_positive_coefficient d zero hd).eqTrans
        ((GaussianRationalNaturalScale.natScale_one_canonical (Γ := Γ) (coefficient (zero : PTm n))
          (coefficient_canonical zero)).eqSymm.eqTrans
          ((CountedDiskMercatorEuler.weighted_coefficient zero).eqTrans GaussianRationalParityPower.parity_zero)))
  exact (congrAp3 hornerF ((quotient_length C qzero d).eqTrans hds) (.eqRefl _) (.eqRefl _)).eqTrans
    ((horner_succ Q qzero j).eqTrans
      ((qadd_congr (qmul_zero_right _)
        ((quotient_recurrence C qzero d j (lt_congr (.eqRefl _) hds.eqSymm (le_refl _))).eqTrans
          ((qadd_congr (qmul_zero_right _) e).eqTrans (qzero_add _ qone_canonical)))).eqTrans
        (qzero_add _ qone_canonical)))

private theorem slope_alt (d w : PTm n) (hw : Γ ⊢[PRAAx] le one (normNumerator w)) :
    Γ ⊢[PRAAx] slope (polynomial d) w d ≐ powerSum (qnegative w) d := by
  have inv := reciprocal_identity w hw
  exact (multiply_inverse_cancel w (reciprocal w) _ inv (slope_canonical _ _ _)).eqSymm.eqTrans
    ((qmul_congr (.eqRefl _) ((CountedDiskMercatorEuler.euler_value d w).eqTrans (qmul_commutative _ w))).eqTrans
      (multiply_inverse_cancel w (reciprocal w) _ inv
        (GaussianRationalFiniteSum.sum_canonical powerBody d (qnegative w))))

private theorem negative_product (a b : PTm n) : Γ ⊢[PRAAx]
    qmul (qnegative a) b ≐ qnegative (qmul a b) :=
  (qmul_congr (negative_as_minusOne a) (.eqRefl _)).eqTrans
    ((qmul_associative minusOne a b).eqTrans (negative_as_minusOne _).eqSymm)

private theorem sub_negated_one (w : PTm n) : Γ ⊢[PRAAx]
    qsub (qnegative w) qone ≐ qnegative (qadd qone w) :=
  (qadd_congr (negative_as_minusOne w) (negative_as_minusOne qone)).eqTrans
    ((qmul_add minusOne w qone).eqSymm.eqTrans
      ((qmul_congr (.eqRefl _) (qadd_commutative _ _)).eqTrans (negative_as_minusOne _).eqSymm))

/-- The original synthetic slope times the affine value leaves exactly the
first omitted alternating power. The zero basepoint is included. -/
theorem slope_times_affine (d w : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hw : Γ ⊢[PRAAx] canonical w) : Γ ⊢[PRAAx]
    qmul (qadd qone w) (slope (polynomial d) w d) ≐ qsub qone (power (qnegative w) d) := by
  let a := qadd qone w; let s := slope (polynomial d) w d
  let z := qnegative w; let p := power z d
  refine .orE (lt_or_le zero (normNumerator w)) ?_ ?_
  · have neg : (lt zero (normNumerator w) :: Γ) ⊢[PRAAx] qnegative (qmul a s) ≐ qsub p qone :=
      (negative_product a s).eqSymm.eqTrans
        ((qmul_congr (sub_negated_one w).eqSymm (slope_alt d w Prf.hyp0)).eqTrans
          ((qmul_commutative _ _).eqTrans (telescope z d)))
    exact (GaussianDeterminantSignTransport.negative_involution _ (qmul_canonical _ _)).eqSymm.eqTrans
      (Prf.eqTrans (by
        ipra_congr (qnegative (var 0) : PTm 1) with [neg] using [a, s, p])
        (GaussianRationalDistanceOrder.reversed_difference p qone))
  · have wz := GaussianRationalFiniteRoots.canonical_zero_of_norm_zero w hw.wk (le_antisymm Prf.hyp0 (zero_le _))
    exact (qmul_congr
      ((qadd_congr (.eqRefl _) wz).eqTrans (GaussianReciprocalHorner.qadd_zero_right _ qone_canonical))
      (Prf.eqTrans (by
        ipra_congr (slope (var 0) (var 1) (var 2) : PTm 3) with [Prf.eqRefl (polynomial d), wz, Prf.eqRefl d])
        (slope_zero d hd.wk))).eqTrans ((qmul_one_right _ qone_canonical).eqTrans
      ((qsub_congr (.eqRefl _)
        ((congrAp2 GaussianRationalReciprocal.powerF (Common.pos_of_one_le hd.wk)
          (Prf.eqTrans (by
            ipra_congr (qnegative (var 0) : PTm 1) with [wz])
            ((negative_as_minusOne _).eqTrans (qmul_zero_right _)))).eqTrans
          ((power_succ _ _).eqTrans (qmul_zero_right _)))).eqTrans
        (GaussianRationalReconstruction.qsub_zero_right _ qone_canonical)).eqSymm)

/-- The error of the actual finite slope relative to the reciprocal is a
single first omitted power times the reciprocal. -/
theorem slope_reciprocal_identity (d w D : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hw : Γ ⊢[PRAAx] canonical w) (hD : Γ ⊢[PRAAx] le one D)
    (ha : Γ ⊢[PRAAx] lower (qadd qone w) one D) : Γ ⊢[PRAAx]
    qsub (slope (polynomial d) w d) (reciprocal (qadd qone w)) ≐
      qmul (reciprocal (qadd qone w)) (qnegative (power (qnegative w) d)) := by
  let a := qadd qone w; let r := reciprocal a
  exact (qsub_congr
    ((multiply_inverse_cancel a r _ (reciprocal_identity_of_lower a one D (le_refl _) hD ha)
      (slope_canonical _ _ _)).eqSymm.eqTrans (qmul_congr (.eqRefl _) (slope_times_affine d w hd hw)))
    (qmul_one_right _ (GaussianRationalReciprocal.reciprocal_canonical _)).eqSymm).eqTrans
    ((multiplication_difference r _ _).eqTrans
      (qmul_congr (.eqRefl _) (qadd_sub_cancel qone (qnegative _) (qnegative_canonical _))))

/-- Explicit geometric decay for the original finite slope on a strict disk. -/
theorem slope_reciprocal_error (d w D : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hw : Γ ⊢[PRAAx] canonical w) (hD : Γ ⊢[PRAAx] le one D)
    (ha : Γ ⊢[PRAAx] lower (qadd qone w) one D)
    (hb : Γ ⊢[PRAAx] bounded w (pred D) D) : Γ ⊢[PRAAx]
    GaussianRationalMetric.distanceBounded (slope (polynomial d) w d)
      (reciprocal (qadd qone w)) (D*pw (pred D) d) (pw D d) := by
  have hpow : Γ ⊢[PRAAx] le one (pw D d) := BlockChain.one_le_pw' hD d
  exact bound_congr (slope_reciprocal_identity d w D hd hw hD ha).eqSymm
    (.eqRefl _) (mul_comm one _ |>.eqTrans (Common.mul_one_right _))
    (bounded_product _ _ D one (pw (pred D) d) (pw D d) (le_refl _) hpow
      (inverse_bound _ _ _ (le_refl _) hD ha)
      (bounded_negative _ _ _ hpow (bounded_power (qnegative w) (pred D) D d hD (bounded_negative w _ _ hD hb))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorSlope
