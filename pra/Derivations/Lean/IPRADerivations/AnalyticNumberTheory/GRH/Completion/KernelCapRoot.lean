import IPRADerivations.AnalyticNumberTheory.GRH.Completion.DensityUpperMass
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.PolynomialFactors.GaussianRationalLinearProduct
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerDifference
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalConjugation
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerBounds
import IPRADerivations.Analysis.Exponential.Names.Identities.GaussianExponentialRealPart

/-!
# Root monotonicity for Gaussian rationals

For Gaussian rationals `s`, `z`, `t` (`|·|` the Euclidean norm of `GaussianRationalMetric`):

* `lower_one`, `lower_power`: `|1| ≥ 1`, and `|s| ≥ A/B` gives `|s^k| ≥ A^k/B^k` (quantifier-free
  induction on `k`, `GaussianRationalLowerBounds.product_lower`);
* `bounded_or_lower`: `|s| ≤ A/B` or `|s| ≥ A/B` (the two rational comparisons are the two sides of
  one order comparison of naturals);
* `cleared_absurd`: the cleared arithmetic `P² X ≤ N ≤ 4X`, `P ≥ 4`, `X ≥ 1` is contradictory;
* `root_cap`: **the root of a small power is small**: `|s^k| ≤ 2` with `k ≥ 2` gives `|s| ≤ 2` (else
  `|s| ≥ 2` and `|s^k| ≥ 2^k ≥ 4`);
* `norm_square_bounded`: `|s| ≤ A` gives `|s s̄| = |s|² ≤ A²` for the embedded squared norm
  `embed(qnormSq s)` (`GaussianExponentialRealPart.conjugate_product`);
* `near_bounded`: `|z - t| ≤ ε/D` with `ε ≤ D` and `|t| ≤ 1` gives `|z| ≤ 2` (`z` canonical).

Not proved here: nothing is assumed beyond the displayed hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.KernelCapRoot

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (canonical positive_product)
open GaussianRationalMetric (qsub qnormSq bounded distanceBounded bounded_to_cleared)
open GaussianRationalReciprocal (power power_zero power_succ qone bound_congr bounded_product)
open GaussianRationalLowerBounds (lower lower_congr product_lower lower_from_representation lower_to_cleared)
open GaussianRationalL1 (rawGaussian rawDen raw_represents raw_den_positive)
open GaussianRationalPowerDifference (bounded_sum_one)
open RationalGaussianEmbedding (embed)
open DensityUpperCap (bounded_rescale)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-! ### Lower bounds of powers -/

/-- `|1| ≥ 1`. -/
theorem lower_one : Γ ⊢[PRAAx] lower (qone : PTm n) one one :=
  lower_from_representation qone ComplexLogarithmRemainder.oneCode one one one (le_refl one) (le_refl one)
    (GaussianRationalHorner.ofGaussian_represents _ _ (le_refl _))
    (le_congr (.eqRefl _) (congrMul (.eqRefl _) ((one_mul one).eqTrans ComplexLogarithmRemainder.normSq_one.eqSymm))
      (le_refl _))

/-- `|s| ≥ A/B` gives `|s^k| ≥ A^k/B^k`. -/
theorem lower_power (q A B k : PTm n) (hB : Γ ⊢[PRAAx] le one B) (hq : Γ ⊢[PRAAx] lower q A B) :
    Γ ⊢[PRAAx] lower (power q k) (pw A k) (pw B k) := by
  ipra_induct k (by simp [lower, RationalArgmin.rationalLE, le_QF])
  · exact lower_congr (power_zero q).eqSymm (pw_zero A).eqSymm (pw_zero B).eqSymm lower_one
  · ipra_step [ih] with [hB, hq] using [GaussianRationalLowerBounds.subst_lower]
    exact lower_congr (power_succ _ _).eqSymm (pw_succ _ _).eqSymm (pw_succ _ _).eqSymm
      (product_lower _ _ _ _ _ _ (pw_one_le hB _) hB ih hq)

/-- `|s| ≤ A/B` or `|s| ≥ A/B`. -/
theorem bounded_or_lower (q A B : PTm n) : Γ ⊢[PRAAx] bounded q A B ⋎ lower q A B := by
  unfold GaussianRationalMetric.bounded GaussianRationalLowerBounds.lower RationalArgmin.rationalLE
  exact le_total _ _

/-! ### Roots -/

/-- The cleared arithmetic of the root bound is contradictory: `P² X ≤ N`, `N ≤ 4X`, `4 ≤ P`, `1 ≤ X`. -/
theorem cleared_absurd (P X N : PTm n) (φ : Fm PTm n) (c1 : Γ ⊢[PRAAx] le (P*P*X) N)
    (c2 : Γ ⊢[PRAAx] le ((one*one)*N) ((two*two)*X)) (hP : Γ ⊢[PRAAx] le (two*two) P)
    (hX : Γ ⊢[PRAAx] le one X) : Γ ⊢[PRAAx] φ :=
  not_succ_le_self ((two*two)*X) φ (by ipra_le sl c1+sl c2+sl hP*(𝔞 P+4)*𝔞 X+12*sl hX+11)

/-- **The root of a small power is small**: `|s^k| ≤ 2` and `k ≥ 2` give `|s| ≤ 2`. -/
theorem root_cap (s k : PTm n) (hk : Γ ⊢[PRAAx] le two k) (h : Γ ⊢[PRAAx] bounded (power s k) two one) :
    Γ ⊢[PRAAx] bounded s two one := by
  ipra_cases (bounded_or_lower s two one) as [hb, hl] with [hk, h]
  · exact hb
  · let z := power s k
    exact cleared_absurd (pw two k) (rawDen z*rawDen z) (ComplexLogarithmRemainder.normSq (rawGaussian z)) _
      (le_congr (.eqRefl _) (by ipra_rw! [pw_base_one k])
        (lower_to_cleared z (rawGaussian z) (rawDen z) (pw two k) (pw one k) (raw_den_positive z)
          (pw_one_le (le_refl one) k) (raw_represents z) (lower_power s two one k (le_refl one) hl)))
      (bounded_to_cleared z (rawGaussian z) (rawDen z) two one (raw_den_positive z)
        (le_refl one) (raw_represents z) h)
      (le_congr (by ipra_rw! [pw_succ two one, pw_one two]) (.eqRefl _) (pw_le_pw_exp Common.one_le_two hk))
      (positive_product _ _ (raw_den_positive z) (raw_den_positive z))

/-! ### The squared norm and the triangle inequality -/

/-- `|s| ≤ A` gives `|s|² ≤ A²` for the embedded squared norm. -/
theorem norm_square_bounded (s A : PTm n) (h : Γ ⊢[PRAAx] bounded s A one) :
    Γ ⊢[PRAAx] bounded (embed (qnormSq s)) (A*A) one :=
  bound_congr (GaussianExponentialRealPart.conjugate_product s) (.eqRefl _) (one_mul one)
    (bounded_product s (GaussianRationalConjugation.point s) A one A one (le_refl one) (le_refl one) h
      (GaussianRationalConjugation.point_bound s A one (le_refl one) h))

/-- `|z - t| ≤ ε/D`, `ε ≤ D` and `|t| ≤ 1` give `|z| ≤ 1 + 1`. -/
theorem near_bounded (z t ε D : PTm n) (hz : Γ ⊢[PRAAx] canonical z) (hD : Γ ⊢[PRAAx] le one D)
    (ht : Γ ⊢[PRAAx] bounded t one one) (hd : Γ ⊢[PRAAx] distanceBounded z t ε D)
    (hε : Γ ⊢[PRAAx] le ε D) : Γ ⊢[PRAAx] bounded z (one+one) one :=
  bound_congr (GaussianRationalLinearProduct.add_sub_right t z hz) (.eqRefl _) (.eqRefl _)
    (bounded_sum_one ht (bounded_rescale _ _ _ _ _ hD (le_refl one) hd
      (le_congr (Common.mul_one_right ε).eqSymm (one_mul D).eqSymm hε)))

#print axioms lower_power
#print axioms bounded_or_lower
#print axioms root_cap
#print axioms norm_square_bounded
#print axioms near_bounded

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.KernelCapRoot
