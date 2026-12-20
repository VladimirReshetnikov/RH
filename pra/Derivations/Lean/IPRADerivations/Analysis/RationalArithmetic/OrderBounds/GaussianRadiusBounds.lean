import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianNaturalFraction

/-! # Elementary bounds for Gaussian points on the nonnegative real axis

A positive common denominator lets us compare numerators directly and
subtract ordered radii before passing to geometric sums or distance bounds. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.Analysis.GaussianRadiusBounds

open_ipra
open GaussianDominantPairAlgebra (radiusNumerator represents_cross)
open GaussianRootAlgebra (equal_re re_scale)
open GaussianRationalHorner (represents_congr)
open ComplexLogarithmRemainder (eval_re_code)
open GaussianDominantPairAlgebra
  (radiusPoint radius_bounded radius_congr radius_represents radius_numerator_norm)
open GaussianNaturalFraction (diagonal_point radius_add_same radius_rescale)
open GaussianRationalHorner (ofGaussian_canonical qzero)
open GaussianRationalMetric (bounded bounded_to_cleared qsub)
open GaussianRationalReciprocal (bound_congr qone)
open GaussianRationalSyntheticDivision (qadd_sub_cancel qsub_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem zero_radius (F : PTm n) (hF : Γ ⊢[PRAAx] le one F) : Γ ⊢[PRAAx] radiusPoint zero F ≐ qzero :=
  (radius_congr (zero_mul F).eqSymm (one_mul F).eqSymm).eqTrans
    (radius_rescale zero one F (le_refl one) hF)

theorem zero_of_numerator {a b : PTm n} (ha : Γ ⊢[PRAAx] a ≐ zero) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] radiusPoint a b ≐ qzero :=
  (radius_congr ha (.eqRefl b)).eqTrans (zero_radius b hb)

/-- Two rational points are equal when their cross products are. -/
theorem radius_cross {A B C D : PTm n} (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] A*D ≐ C*B) : Γ ⊢[PRAAx] radiusPoint A B ≐ radiusPoint C D :=
  (radius_rescale A B D hB hD).eqSymm.eqTrans
    ((radius_congr h (mul_comm B D)).eqTrans (radius_rescale C D B hD hB))

/-- Equal fractions have equal cross products. -/
theorem fraction_cross (A B C D : PTm n) (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] radiusPoint A B ≐ radiusPoint C D) : Γ ⊢[PRAAx] A*D ≐ C*B := by
  have e := equal_re (represents_cross (radiusPoint C D) (radiusNumerator A) (radiusNumerator C) B D
    (represents_congr h (GaussianRootAlgebra.equal_refl _) (.eqRefl _) (radius_represents A B hB))
    (radius_represents C D hD))
  simp only [re_scale, radiusNumerator, eval_re_code, ZT.toZ_ofNat] at e
  apply deriveNat; ipra_simps; linear_combination e

theorem bound_to_cleared (a F E D : PTm n) (hF : Γ ⊢[PRAAx] le one F) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] bounded (radiusPoint a F) E D) : Γ ⊢[PRAAx] le (D*a) (E*F) := by
  have hsq := bounded_to_cleared _ _ _ _ _ hF hD (radius_represents a F hF) h
  exact Common.le_of_sq_le (le_congr
    ((congrMul (.eqRefl _) (radius_numerator_norm a)).eqTrans (by ipra_ring)) (by ipra_ring) hsq)

/-- A positive numerator gives a nonzero Gaussian point at every positive denominator. -/
theorem radius_ne_zero (a b : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] neg (radiusPoint a b ≐ GaussianRationalHorner.qzero) := by
  ipra_enter [e] with [ha,hb]
  have z := bound_congr e.eqSymm (.eqRefl _) (.eqRefl _)
    (radius_bounded zero one (le_refl one))
  have h := bound_to_cleared a b zero one hb (le_refl one) z
  exact lt_irrefl zero _ (le_trans ha (le_congr (one_mul a) (zero_mul b) h))

theorem unit_radius (A D : PTm n) (hD : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] le A D) :
    Γ ⊢[PRAAx] bounded (radiusPoint A D) one one :=
  GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ hD (le_refl one)
    (le_congr (Common.mul_one_right A).eqSymm (one_mul D).eqSymm h) (radius_bounded A D hD)

theorem radius_sub_of_le (A B D : PTm n)
    (hle : Γ ⊢[PRAAx] le B A) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] qsub (radiusPoint A D) (radiusPoint B D) ≐ radiusPoint (monus A B) D :=
  (qsub_congr (radius_congr (eq_add_of_le hle) (.eqRefl D)) (.eqRefl _)).eqTrans
    ((qsub_congr (radius_add_same B (monus A B) D hD).eqSymm (.eqRefl _)).eqTrans
      (qadd_sub_cancel _ _ (ofGaussian_canonical _ _ hD)))

theorem one_minus_ratio (U V : PTm n) (hV : Γ ⊢[PRAAx] le one V) (hle : Γ ⊢[PRAAx] le U V) :
    Γ ⊢[PRAAx] qsub qone (radiusPoint U V) ≐ radiusPoint (monus V U) V :=
  (qsub_congr (diagonal_point V hV).eqSymm (.eqRefl _)).eqTrans
    (radius_sub_of_le V U V hle hV)

#print axioms zero_radius
#print axioms zero_of_numerator
#print axioms radius_cross
#print axioms fraction_cross
#print axioms bound_to_cleared
#print axioms radius_ne_zero
#print axioms unit_radius
#print axioms radius_sub_of_le
#print axioms one_minus_ratio

end LeanProofs.IPRA.Analysis.GaussianRadiusBounds
