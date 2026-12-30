import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRationalNormSquareTransport
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumConstants

/-! # Conjugation followed by a unit multiplier

Preserve the exact squared norm and transport a distance estimate
at the original precision. No canonicality assumption on the inputs
is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianRationalConjugation

open_ipra

open GaussianRationalHorner (qmul)
open GaussianRationalMetric (qnormSq qnormSq_represents qnormSq_canonical distanceBounded)
open GaussianRationalL1 (rawGaussian rawDen raw_represents raw_den_positive)
open GaussianRationalProductWitness (norm_multiply)
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalRoundedPower (multiply_distance_bound)
open GaussianRationalPowerAlgebra (unit_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem conjugate_norm (q : PTm n) : Γ ⊢[PRAAx] qnormSq (point q) ≐ qnormSq q := by
  have hD := raw_den_positive (Γ := Γ) q
  have hD2 := GaussianRationalHorner.positive_product _ _ hD hD
  apply RationalFiniteSum.canonical_equal _ _ _ _ (rawDen q*rawDen q) (rawDen q*rawDen q)
    (qnormSq_canonical _) (qnormSq_canonical _)
    (qnormSq_represents _ _ _ hD (point_represents _ _ _ hD (raw_represents q)))
    (qnormSq_represents _ _ _ hD (raw_represents q)) hD2 hD2
  apply ZT.derive
  simp only [ZT.toZ_mul, ZT.toZ_ofNat]
  rw [natEq (GaussianRationalReciprocal.norm_conjugate (Γ := Γ) (rawGaussian q))]

theorem unit_reflection_norm (p q : PTm n) (hp : Γ ⊢[PRAAx] qnormSq p ≐ fraction one one) :
    Γ ⊢[PRAAx] qnormSq (qmul p (point q)) ≐ qnormSq q :=
  (norm_multiply p (point q)).eqTrans
    ((RationalAlgebra.multiply_congr hp (conjugate_norm q)).eqTrans
      ((RationalAlgebra.multiply_commutative _ _).eqTrans
        (RationalSumConstants.multiply_one_right _ (qnormSq_canonical _))))

theorem unit_reflection_distance (p u v a b : PTm n)
    (hp : Γ ⊢[PRAAx] qnormSq p ≐ fraction one one) (hb : Γ ⊢[PRAAx] le one b)
    (h : Γ ⊢[PRAAx] distanceBounded u v a b) :
    Γ ⊢[PRAAx] distanceBounded (qmul p (point u)) (qmul p (point v)) a b :=
  multiply_distance_bound _ _ _ _ _ hb (unit_bounded p hp) (point_distance u v a b hb h)

#print axioms conjugate_norm
#print axioms unit_reflection_norm
#print axioms unit_reflection_distance

end LeanProofs.IPRA.Analysis.GaussianRationalConjugation
