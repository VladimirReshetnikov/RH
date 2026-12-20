import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerAlgebra

/-! # Distributivity for Gaussian rationals

These identities are equalities of normalized output codes. The inputs
may have independent denominators and need not be canonical. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalDistributivity

open_ipra
open GaussianRationalHorner (qadd qmul positive_product qadd_represents qmul_represents
  represents_congr canonical_unique)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr rescale_to)
open GaussianRationalMetric (qnegative qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Distributivity for the actual independently normalized product codes. -/
theorem qmul_add (a b c : PTm n) : Γ ⊢[PRAAx]
    qmul a (qadd b c) ≐ qadd (qmul a b) (qmul a c) := by
  let E := rawDen a*rawDen b*rawDen c
  have d : Γ ⊢[PRAAx] le one E := positive_product _ _
    (positive_product _ _ (raw_den_positive a) (raw_den_positive b)) (raw_den_positive c)
  have ha := rescale_to a (rawGaussian a) (rawDen a) (rawDen b*rawDen c) E
    (raw_represents (Γ := Γ) a) (by unfold E; ipra_ring)
  have hb := rescale_to b (rawGaussian b) (rawDen b) (rawDen a*rawDen c) E
    (raw_represents (Γ := Γ) b) (by unfold E; ipra_ring)
  have hc := rescale_to c (rawGaussian c) (rawDen c) (rawDen a*rawDen b) E
    (raw_represents (Γ := Γ) c) (by unfold E; ipra_ring)
  have left := qmul_represents _ _ _ _ _ _ d d ha (qadd_represents _ _ _ _ _ d hb hc)
  have right := qadd_represents _ _ _ _ _ (positive_product E E d d)
    (qmul_represents _ _ _ _ _ _ d d ha hb) (qmul_represents _ _ _ _ _ _ d d ha hc)
  apply canonical_unique _ _ _ _ (GaussianRationalHorner.qmul_canonical _ _)
    (GaussianRationalHorner.qadd_canonical _ _) (positive_product E E d d) (hrv := right)
  apply represents_congr (.eqRefl _) (hAB := .eqRefl _) (h := left)
  apply GaussianRootAlgebra.equal_of_values
  all_goals simp only [GaussianRootAlgebra.re_mul,GaussianRootAlgebra.im_mul,
    GaussianRootAlgebra.re_add,GaussianRootAlgebra.im_add]; ring

/-- Right distributivity of multiplication on the same normalized codes. -/
theorem qadd_mul (a b c : PTm n) : Γ ⊢[PRAAx]
    qmul (qadd a b) c ≐ qadd (qmul a c) (qmul b c) :=
  (qmul_commutative _ _).eqTrans
    ((qmul_add c a b).eqTrans (qadd_congr
      (qmul_commutative _ _)
      (qmul_commutative _ _)))

/-- A sign can be moved from the product to its first factor. -/
theorem negative_product (z v : PTm n) : Γ ⊢[PRAAx]
    qnegative (qmul z v) ≐ qmul (qnegative z) v := by
  let A := rawGaussian z
  let B := rawGaussian v
  let D := rawDen z*rawDen v
  have hz := raw_den_positive (Γ := Γ) z
  have hv := raw_den_positive (Γ := Γ) v
  have hd : Γ ⊢[PRAAx] le one D := positive_product _ _ hz hv
  have product := qmul_represents _ _ _ _ _ _ hz hv (raw_represents z) (raw_represents v)
  apply canonical_unique _ _ (ComplexLogarithmRemainder.neg (ComplexLogarithmRemainder.mul A B)) D
    (GaussianRationalMetric.qnegative_canonical _) (GaussianRationalHorner.qmul_canonical _ _) hd
    (GaussianRationalMetric.qnegative_represents _ _ _ product)
  exact represents_congr (.eqRefl _) (by
    apply GaussianRootAlgebra.equal_of_values <;>
      simp only [GaussianRootAlgebra.re_mul,GaussianRootAlgebra.im_mul,GaussianRootAlgebra.re_neg,
        GaussianRootAlgebra.im_neg] <;> ring) (.eqRefl _)
    (qmul_represents _ _ _ _ _ _ hz hv
      (GaussianRationalMetric.qnegative_represents _ _ _ (raw_represents z)) (raw_represents v))

theorem difference_negative_product (a z v : PTm n) : Γ ⊢[PRAAx]
    qsub a (qmul z v) ≐ qadd a (qmul (qnegative z) v) :=
  qadd_congr (.eqRefl _) (negative_product z v)

/-- Right distributivity over subtraction follows from addition and the product sign. -/
theorem qsub_mul (a b c : PTm n) : Γ ⊢[PRAAx]
    qmul (qsub a b) c ≐ qsub (qmul a c) (qmul b c) :=
  (qadd_mul a (qnegative b) c).eqTrans (difference_negative_product (qmul a c) b c).eqSymm

/-- Left distributivity over subtraction, including noncanonical input codes. -/
theorem qmul_sub (a b c : PTm n) : Γ ⊢[PRAAx]
    qmul a (qsub b c) ≐ qsub (qmul a b) (qmul a c) :=
  (qmul_commutative a _).eqTrans
    ((qsub_mul b c a).eqTrans (qsub_congr (qmul_commutative b a) (qmul_commutative c a)))

#print axioms qmul_add
#print axioms qadd_mul
#print axioms negative_product
#print axioms qsub_mul
#print axioms qmul_sub

end LeanProofs.IPRA.Analysis.GaussianRationalDistributivity
