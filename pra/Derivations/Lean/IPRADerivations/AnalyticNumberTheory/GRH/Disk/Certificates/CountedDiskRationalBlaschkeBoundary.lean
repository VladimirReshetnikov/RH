import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Certificates.CountedDiskRationalBlaschke
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRationalNormSquareTransport
import IPRADerivations.Analysis.Names.Rates.Order.GaussianRationalLowerPerturbation
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumConstants
import IPRADerivations.Analysis.Polynomials.RootFinding.Descent.Monic.GaussianMonicResidualRadius
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! # Exact boundary and center values of the rational disk factor -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskRationalBlaschkeBoundary

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskRationalBlaschke (denominator factor denominator_distance)
open GaussianRationalHorner (canonical qmul qzero)
open GaussianRationalMetric (bounded qsub qnegative qnormSq qnormSq_represents qnormSq_canonical)
open GaussianRationalReciprocal (qone reciprocal bounded_product reciprocal_identity)
open GaussianRationalConjugation (point point_bound point_represents)
open GaussianRationalLowerBounds (lower lower_congr norm_positive)
open GaussianRationalL1 (rawGaussian rawDen raw_represents raw_den_positive)
open GaussianRationalSyntheticDivision (qmul_congr qzero_add)
open GaussianRationalPowerAlgebra (norm_one unit_bounded)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalProductWitness (norm_multiply qnormSq_congr)
open GaussianEuclideanDistanceName (fraction)
open RationalGaussianEmbedding (embed_congr embed_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- At every query on the closed normalized disk, the denominator is
at least one fifteenth away from zero. -/
theorem denominator_lower (a z : PTm n)
    (ha : Γ ⊢[PRAAx] bounded a (num 14) (num 15)) (hz : Γ ⊢[PRAAx] bounded z one one) :
    Γ ⊢[PRAAx] lower (denominator a z) one (num 15) := by
  have h15 : Γ ⊢[PRAAx] le one (num 15) := Common.one_le_succ (num 14)
  have prod := bounded_product (point a) z (num 14) (num 15) one one
    h15 (le_refl one) (point_bound _ _ _ h15 ha) hz
  have cap := GaussianRationalReciprocal.bound_congr (.eqRefl _) (Common.mul_one_right _) (Common.mul_one_right _) prod
  have near := denominator_distance a z (num 14) (num 15) h15 cap
  have gap : Γ ⊢[PRAAx] monus (num 15) (num 14) ≐ one := by
    exact (congrMonus (show Γ ⊢[PRAAx] num 15 ≐ one+num 14 by ipra_ring) (.eqRefl _)).eqTrans (add_monus one (num 14))
  exact lower_congr (.eqRefl _) gap (.eqRefl _)
    (GaussianRationalLowerPerturbation.lower_near_unit _ _ _ h15
      (by ipra_le 1) near)

theorem factor_mul_denominator (a z : PTm n)
    (ha : Γ ⊢[PRAAx] bounded a (num 14) (num 15)) (hz : Γ ⊢[PRAAx] bounded z one one) :
    Γ ⊢[PRAAx] qmul (factor a z) (denominator a z) ≐ qsub z a := by
  have hpos := norm_positive (denominator a z) one (num 15) (le_refl one)
    (Common.one_le_succ (num 14)) (denominator_lower a z ha hz)
  ipra_gauss_eq with [hpos] using [factor]

theorem factor_center (a : PTm n) (ha : Γ ⊢[PRAAx] bounded a (num 14) (num 15)) :
    Γ ⊢[PRAAx] factor a qzero ≐ qnegative a := by
  have denom : Γ ⊢[PRAAx] denominator a qzero ≐ qone := by
    ipra_gauss_eq using [denominator]
  have hz := GaussianMonicResidualRadius.zero_bounded (Γ := Γ) one one (le_refl one)
  have step1 : Γ ⊢[PRAAx] factor a qzero ≐ qmul (factor a qzero) qone :=
    (qmul_one_right (factor a qzero) (GaussianRationalHorner.qmul_canonical _ _)).eqSymm
  have step2 := step1.eqTrans (qmul_congr (.eqRefl (factor a qzero)) denom.eqSymm)
  exact (step2.eqTrans (factor_mul_denominator a qzero ha hz)).eqTrans
    (qzero_add _ (GaussianRationalMetric.qnegative_canonical _))

private theorem conjugate_norm (q : PTm n) : Γ ⊢[PRAAx] qnormSq (point q) ≐ qnormSq q := by
  let x := rawGaussian q
  let D := rawDen q
  have hD := raw_den_positive (Γ := Γ) q
  have hQ := raw_represents (Γ := Γ) q
  have hD2 := GaussianRationalHorner.positive_product _ _ hD hD
  apply RationalFiniteSum.canonical_equal _ _ _ _ (D*D) (D*D)
    (qnormSq_canonical _) (qnormSq_canonical _)
    (qnormSq_represents _ _ _ hD (point_represents _ _ _ hD hQ))
    (qnormSq_represents _ _ _ hD hQ) hD2 hD2
  apply ZT.derive
  simp only [ZT.toZ_mul, ZT.toZ_ofNat]
  rw [natEq (GaussianRationalReciprocal.norm_conjugate (Γ := Γ) x)]

/-- Reflection preserves the linear factor norm on the exact unit
circle for every canonical root, independently of its radius. -/
theorem unit_boundary_norm (a z : PTm n) (hca : Γ ⊢[PRAAx] canonical a)
    (hcz : Γ ⊢[PRAAx] canonical z) (hz : Γ ⊢[PRAAx] qnormSq z ≐ fraction one one) :
    Γ ⊢[PRAAx] qnormSq (qsub z a) ≐ qnormSq (denominator a z) := by
  let _ := hca
  let _ := hcz
  let d := denominator a z
  have circle : Γ ⊢[PRAAx] qmul z (point z) ≐ qone :=
    (GaussianRationalNormSquareTransport.actual_squared_norm z).eqTrans ((embed_congr hz).eqTrans embed_one)
  have numerator : Γ ⊢[PRAAx] qmul z (point d) ≐ qsub z a := by
    ipra_gauss_eq with [circle] using [d, denominator]
  exact (qnormSq_congr numerator.eqSymm).eqTrans ((norm_multiply z (point d)).eqTrans
    ((RationalAlgebra.multiply_congr hz (conjugate_norm d)).eqTrans
      ((RationalAlgebra.multiply_commutative _ _).eqTrans
        (RationalSumConstants.multiply_one_right _ (qnormSq_canonical _)))))

/-- On the exact normalized circle the actual rational factor has
squared norm one. -/
theorem factor_boundary (a z : PTm n) (hca : Γ ⊢[PRAAx] canonical a) (hcz : Γ ⊢[PRAAx] canonical z)
    (ha : Γ ⊢[PRAAx] bounded a (num 14) (num 15))
    (hz : Γ ⊢[PRAAx] qnormSq z ≐ fraction one one) :
    Γ ⊢[PRAAx] qnormSq (factor a z) ≐ fraction one one := by
  let d := denominator a z
  have inverse := reciprocal_identity d
    (norm_positive d one (num 15) (le_refl one) (Common.one_le_succ (num 14))
      (denominator_lower a z ha (unit_bounded z hz)))
  dsimp only [factor, d] at inverse ⊢
  exact (norm_multiply (qsub z a) (reciprocal (denominator a z))).eqTrans
    ((RationalAlgebra.multiply_congr (unit_boundary_norm a z hca hcz hz) (.eqRefl _)).eqTrans
      ((norm_multiply (denominator a z) (reciprocal (denominator a z))).eqSymm.eqTrans
        ((qnormSq_congr inverse).eqTrans norm_one)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskRationalBlaschkeBoundary
