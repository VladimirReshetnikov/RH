import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerBounds

/-!
# Lower bounds for real fractions in Gaussian rational arithmetic

A comparison by cross multiplication suffices for the squared norm
inequality, including when the real fraction occurs with a minus sign.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalLowerBounds

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open GaussianDominantPairAlgebra (radiusPoint radius_numerator_norm radius_represents)
open GaussianRationalMetric (bounded qnegative)
open GaussianRationalHorner (ofGaussian_canonical)
open GaussianRationalInvertibleNorm (qmul_roundtrip)
open GaussianRationalReciprocal (reciprocal reciprocal_canonical)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalTravelScaling (inverse_radius)
open GaussianReciprocalHorner (qmul_one_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Prove A/B ≤ |a/b| directly from A b ≤ B a. -/
theorem radius_lower_of_cross {a b A B : PTm n}
    (hb : Γ ⊢[PRAAx] le one b) (hB : Γ ⊢[PRAAx] le one B)
    (hle : Γ ⊢[PRAAx] le (A*b) (B*a)) :
    Γ ⊢[PRAAx] lower (radiusPoint a b) A B :=
  lower_from_representation _ _ b A B hb hB (radius_represents a b hb)
    (le_congr (by ipra_ring)
      ((by ipra_ring : Γ ⊢[PRAAx] (B*a)*(B*a) ≐ B*B*(a*a)).eqTrans
        (congrMul (.eqRefl _) (radius_numerator_norm a).eqSymm))
      (le_mul_mono hle hle))

theorem negative_radius_lower_of_cross {a b A B : PTm n}
    (hb : Γ ⊢[PRAAx] le one b) (hB : Γ ⊢[PRAAx] le one B)
    (hle : Γ ⊢[PRAAx] le (A*b) (B*a)) :
    Γ ⊢[PRAAx] lower (qnegative (radiusPoint a b)) A B :=
  RationalArgmin.rationalLE_congr (.eqRefl _)
    (GaussianRationalRelativeTwoTerm.norm_negative (radiusPoint a b)).eqSymm
    (radius_lower_of_cross hb hB hle)

theorem radius_lower_one {a b : PTm n} (hb : Γ ⊢[PRAAx] le one b) (h : Γ ⊢[PRAAx] le b a) :
    Γ ⊢[PRAAx] lower (radiusPoint a b) one one :=
  radius_lower_of_cross hb (le_refl one) (mul_le_mul_left one h)

theorem radius_lower_of_pos {a b : PTm n} (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] lower (radiusPoint a b) one b :=
  radius_lower_of_cross hb hb (le_congr (mul_comm b one) (.eqRefl _) (mul_le_mul_left b ha))

/-- The inverse of the positive fraction a/b has the canonical code for b/a. -/
theorem reciprocal_radius {a b : PTm n} (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] reciprocal (radiusPoint a b) ≐ radiusPoint b a := by
  have inv := reciprocal_identity_of_lower _ one b (le_refl one) hb (radius_lower_of_pos ha hb)
  exact (qmul_roundtrip _ _ _ (inverse_radius a b ha hb) (reciprocal_canonical (radiusPoint a b))).eqSymm.eqTrans
    ((qmul_congr (.eqRefl _) inv).eqTrans (qmul_one_right _ (ofGaussian_canonical _ _ ha)))

theorem totient_radius_lower {q : PTm n} (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] lower (radiusPoint (phi q) one) one one :=
  radius_lower_one (le_refl one)
    (Common.one_le_of_pos (LeanProofs.IPRA.AnalyticNumberTheory.Order.phi_pos (Common.pos_of_one_le hq)))

/-- Normalizing by φ(q) cannot increase an error bound for q ≥ 1. -/
theorem inverse_totient_bound {q : PTm n} (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] bounded (reciprocal (radiusPoint (phi q) one)) one one :=
  inverse_bound _ one one (le_refl one) (le_refl one) (totient_radius_lower hq)

#print axioms radius_lower_of_cross
#print axioms negative_radius_lower_of_cross
#print axioms radius_lower_one
#print axioms radius_lower_of_pos
#print axioms reciprocal_radius
#print axioms totient_radius_lower
#print axioms inverse_totient_bound

end LeanProofs.IPRA.Analysis.GaussianRationalLowerBounds
