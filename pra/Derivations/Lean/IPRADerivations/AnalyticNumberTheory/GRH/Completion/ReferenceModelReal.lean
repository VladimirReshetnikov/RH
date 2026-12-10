import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ReferenceModelAlgebra
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.JoinNoGoOrder
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalReciprocalLower

/-!
# The reference model at a real point between `β` and `1`

Notation of `ReferenceModelAlgebra`: `factor f x = 1/(f·x·(1 − x))` and
`regular K b κ f x = K/(x − b) + 1/(f·x·(x − 1)) + κ/(x − 1)`, with `f = naturalPoint Q` the
natural number `Q = φ(q) ≥ 1`. In the reference proof the sign of the residue is read at real
points `β < x < 1` (`Lib/Analytic/Landau.lean`, line 218, `hr : ∀ x, β < x → 0 ≤ (r x).re`, with
`r x = n(x)/φ/(x(1 − x))`, `New/Reduction/Zeros/Criterion.lean`): there `x(1 − x) > 0`.

The real point is a canonical Gaussian rational `x` with

* `x` nonnegative real and `|x| ≥ 1/2`  (`x ≥ 1/2`),
* `1 − x` nonnegative real and `|1 − x| ≥ 1/m₂`  (`1 − x ≥ 1/m₂`, so `x < 1`),

and for the regular part `|x − b| ≥ 1/m₁` (the margin `x − β ≥ 1/m₁`; only the modulus is used),
`|K| ≤ Kn`, `|κ| ≤ kn`.

* `positive_reciprocal`: the reciprocal of a canonical nonnegative real of modulus at least
  `A/B > 0` is nonnegative real.
* `unit_interval`: `|x| ≤ 1` and `|1 − x| ≤ 1`.
* `factor_positive`: `c(x)` is nonnegative real.
* `factor_upper`: `|c(x)| ≤ 2·m₂/Q`.
* `factor_lower`: `|c(x)| ≥ 1/Q`.
* `regular_bounded`: `|C(x)| ≤ ((Kn·m₁ + kn·m₂)·Q + 2·m₂)/Q`, that is
  `Kn·m₁ + 2·m₂/Q + kn·m₂`.

These are the hypotheses `factor`, `factorUpper`, `factorLower`, `regular` of
`RealSignTest.real_sign_contradiction` with `cu = 2·m₂`, `cl = 1`, `cv = Q`.

Not proved here: the hypotheses on `x`, `b`, `K`, `κ` displayed in the signatures, and `1 ≤ Q`,
`1 ≤ m₁`, `1 ≤ m₂`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ReferenceModelReal

open_ipra
open LeanProofs.IPRA.Analysis
open RationalSupMetric (denominatorOf)
open ComplexLogarithmRemainder (scale oneCode normSq normSq_scale normSq_one)
open GaussianRationalHorner (canonical qadd qmul positive_product canonical_unique ofGaussian_canonical)
open GaussianRationalMetric (qsub qsub_canonical bounded bounded_of_same_denominator)
open GaussianRationalReciprocal (reciprocal reciprocal_canonical qone bound_congr bounded_product
  bounded_sum qone_bounded)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalLowerBounds (lower lower_congr product_lower inverse_bound
  reciprocal_identity_of_lower)
open GaussianRationalReciprocalLower (inverse_lower)
open GaussianRationalNaturalScale (naturalPoint natural_point_represents)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_represents)
open GaussianPositiveRealArithmetic (positive positive_congr positive_multiply positive_natural
  positive_from_representation numerator natural_representation)
open RealSignPositive (positive_summand_bounded)
open RealSignTest (natural_point_lower)
open JoinNoGoOrder (axis_represents cleared_of_lower)
open ReferenceModelAlgebra (factor regular inverse_unique lower_reflect)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Reciprocals of nonnegative reals -/

private theorem radius_inverse (S D : PTm n) (hS : Γ ⊢[PRAAx] le one S) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] qmul (radiusPoint S D) (radiusPoint D S) ≐ qone := by
  ipra_gauss_eq with [hS, hD] using [radiusPoint, radiusNumerator]

/-- **The reciprocal of a positive real is positive real.** -/
theorem positive_reciprocal (q A B : PTm n) (hc : Γ ⊢[PRAAx] canonical q)
    (hp : Γ ⊢[PRAAx] positive q) (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (hl : Γ ⊢[PRAAx] lower q A B) : Γ ⊢[PRAAx] positive (reciprocal q) := by
  have hD : Γ ⊢[PRAAx] le one (denominatorOf (fstT q)) := RationalArgmin.denominator_positive _
  have cleared := cleared_of_lower q A B hc hp hB hl
  have hS : Γ ⊢[PRAAx] le one (numerator (fstT q)) :=
    GaussianFieldTactics.pos_right_of_pos_mul (le_trans (positive_product A _ hA hD) cleared)
  have rep := axis_represents q (numerator (fstT q)) (denominatorOf (fstT q)) hc hp.andE₁
    (natural_representation (fstT q) hp.andE₂)
  have value : Γ ⊢[PRAAx] q ≐ radiusPoint (numerator (fstT q)) (denominatorOf (fstT q)) :=
    canonical_unique q _ _ _ hc (ofGaussian_canonical _ _ hD) hD rep (radius_represents _ _ hD)
  have inverse : Γ ⊢[PRAAx] reciprocal q ≐ radiusPoint (denominatorOf (fstT q)) (numerator (fstT q)) :=
    inverse_unique q _ _ (reciprocal_canonical q) (ofGaussian_canonical _ _ hS)
      (reciprocal_identity_of_lower q A B hA hB hl)
      ((qmul_congr value (.eqRefl _)).eqTrans (radius_inverse _ _ hS hD))
  exact positive_congr inverse.eqSymm
    (positive_from_representation _ _ _ (ofGaussian_canonical _ _ hS) hS (radius_represents _ _ hS))

/-- `|E| ≤ E` for the natural point `E`. -/
theorem natural_point_bounded (E : PTm n) : Γ ⊢[PRAAx] bounded (naturalPoint E) E one :=
  bounded_of_same_denominator (le_refl one) (natural_point_represents E)
    (le_congr (((normSq_scale E oneCode).eqTrans (congrMul (.eqRefl _) normSq_one)).eqTrans
      (by ipra_ring)).eqSymm (.eqRefl _) (le_refl (E*E)))

/-! ### The unit interval -/

private theorem complement_right (x : PTm n) : Γ ⊢[PRAAx] qadd (qsub qone x) x ≐ qone := by
  ipra_gauss_eq

private theorem complement_left (x : PTm n) : Γ ⊢[PRAAx] qadd x (qsub qone x) ≐ qone := by
  ipra_gauss_eq

/-- **A real point of the unit interval**: `x ≥ 0` and `1 − x ≥ 0` give `|x| ≤ 1`, `|1 − x| ≤ 1`. -/
theorem unit_interval (x : PTm n) (hxc : Γ ⊢[PRAAx] canonical x) (px : Γ ⊢[PRAAx] positive x)
    (p1 : Γ ⊢[PRAAx] positive (qsub qone x)) :
    (Γ ⊢[PRAAx] bounded x one one) ∧ (Γ ⊢[PRAAx] bounded (qsub qone x) one one) :=
  ⟨positive_summand_bounded (qsub qone x) x one one hxc p1 px (le_refl one)
      (bound_congr (complement_right x).eqSymm (.eqRefl _) (.eqRefl _) qone_bounded),
    positive_summand_bounded x (qsub qone x) one one (qsub_canonical qone x) px p1 (le_refl one)
      (bound_congr (complement_left x).eqSymm (.eqRefl _) (.eqRefl _) qone_bounded)⟩

/-! ### The factor `c(x) = 1/(Q·x·(1 − x))` -/

/-- **The factor is nonnegative real** at a real point `1/2 ≤ x`, `1 − x ≥ 1/m₂`. -/
theorem factor_positive (Q x m₂ : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) (hm₂ : Γ ⊢[PRAAx] le one m₂)
    (hxc : Γ ⊢[PRAAx] canonical x) (px : Γ ⊢[PRAAx] positive x)
    (lx : Γ ⊢[PRAAx] lower x one two) (p1 : Γ ⊢[PRAAx] positive (qsub qone x))
    (l1 : Γ ⊢[PRAAx] lower (qsub qone x) one m₂) :
    Γ ⊢[PRAAx] positive (factor (naturalPoint Q) x) := by
  unfold factor
  exact positive_multiply _ _
    (positive_reciprocal (naturalPoint Q) Q one (ofGaussian_canonical _ _ (le_refl one))
      (positive_natural Q) hQ (le_refl one) (natural_point_lower Q))
    (positive_multiply _ _
      (positive_reciprocal x one two hxc px (le_refl one) Common.one_le_two lx)
      (positive_reciprocal (qsub qone x) one m₂ (qsub_canonical qone x) p1 (le_refl one) hm₂ l1))

/-- **The upper bound of the factor**: `|c(x)| ≤ 2·m₂/Q`. -/
theorem factor_upper (Q x m₂ : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) (hm₂ : Γ ⊢[PRAAx] le one m₂)
    (lx : Γ ⊢[PRAAx] lower x one two) (l1 : Γ ⊢[PRAAx] lower (qsub qone x) one m₂) :
    Γ ⊢[PRAAx] bounded (factor (naturalPoint Q) x) (two*m₂) Q := by
  have h11 : Γ ⊢[PRAAx] le one (one*one) := positive_product one one (le_refl one) (le_refl one)
  have uf := inverse_bound (naturalPoint Q) Q one hQ (le_refl one) (natural_point_lower Q)
  have ux := inverse_bound x one two (le_refl one) Common.one_le_two lx
  have u1 := inverse_bound (qsub qone x) one m₂ (le_refl one) hm₂ l1
  have inner := bounded_product _ _ _ _ _ _ (le_refl one) (le_refl one) ux u1
  have all := bounded_product _ _ _ _ _ _ hQ h11 uf inner
  unfold factor
  exact bound_congr (.eqRefl _) (by ipra_ring) (by ipra_ring) all

/-- **The lower bound of the factor**: `|c(x)| ≥ 1/Q`. -/
theorem factor_lower (Q x m₂ : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) (hm₂ : Γ ⊢[PRAAx] le one m₂)
    (hxc : Γ ⊢[PRAAx] canonical x) (px : Γ ⊢[PRAAx] positive x)
    (lx : Γ ⊢[PRAAx] lower x one two) (p1 : Γ ⊢[PRAAx] positive (qsub qone x))
    (l1 : Γ ⊢[PRAAx] lower (qsub qone x) one m₂) :
    Γ ⊢[PRAAx] lower (factor (naturalPoint Q) x) one Q := by
  have h11 : Γ ⊢[PRAAx] le one (one*one) := positive_product one one (le_refl one) (le_refl one)
  obtain ⟨bx, b1⟩ := unit_interval x hxc px p1
  have lf := inverse_lower (naturalPoint Q) Q one hQ (le_refl one)
    (GaussianRationalLowerBounds.norm_positive _ Q one hQ (le_refl one) (natural_point_lower Q))
    (natural_point_bounded Q)
  have lxr := inverse_lower x one one (le_refl one) (le_refl one)
    (GaussianRationalLowerBounds.norm_positive x one two (le_refl one) Common.one_le_two lx) bx
  have l1r := inverse_lower (qsub qone x) one one (le_refl one) (le_refl one)
    (GaussianRationalLowerBounds.norm_positive _ one m₂ (le_refl one) hm₂ l1) b1
  have inner := product_lower _ _ _ _ _ _ (le_refl one) (le_refl one) lxr l1r
  have all := product_lower _ _ _ _ _ _ hQ h11 lf inner
  unfold factor
  exact lower_congr (.eqRefl _) (by ipra_ring) (by ipra_ring) all

/-! ### The regular part `C(x) = K/(x − b) + 1/(Q·x·(x − 1)) + κ/(x − 1)` -/

/-- **The bound of the regular part**: `|C(x)| ≤ ((Kn·m₁ + kn·m₂)·Q + 2·m₂)/Q`. -/
theorem regular_bounded (K b κ Q x Kn kn m₁ m₂ : PTm n) (hQ : Γ ⊢[PRAAx] le one Q)
    (hm₁ : Γ ⊢[PRAAx] le one m₁) (hm₂ : Γ ⊢[PRAAx] le one m₂)
    (lx : Γ ⊢[PRAAx] lower x one two) (l1 : Γ ⊢[PRAAx] lower (qsub qone x) one m₂)
    (lb : Γ ⊢[PRAAx] lower (qsub x b) one m₁)
    (hK : Γ ⊢[PRAAx] bounded K Kn one) (hκ : Γ ⊢[PRAAx] bounded κ kn one) :
    Γ ⊢[PRAAx] bounded (regular K b κ (naturalPoint Q) x) ((Kn*m₁+kn*m₂)*Q+two*m₂) Q := by
  have h11 : Γ ⊢[PRAAx] le one (one*one) := positive_product one one (le_refl one) (le_refl one)
  have hQ11 : Γ ⊢[PRAAx] le one (Q*(one*one)) := positive_product Q _ hQ h11
  have uf := inverse_bound (naturalPoint Q) Q one hQ (le_refl one) (natural_point_lower Q)
  have ux := inverse_bound x one two (le_refl one) Common.one_le_two lx
  have um := inverse_bound (qsub x qone) one m₂ (le_refl one) hm₂ (lower_reflect qone x one m₂ l1)
  have ub := inverse_bound (qsub x b) one m₁ (le_refl one) hm₁ lb
  have t1 := bounded_product _ _ _ _ _ _ (le_refl one) (le_refl one) hK ub
  have t2 := bounded_product _ _ _ _ _ _ hQ h11 uf
    (bounded_product _ _ _ _ _ _ (le_refl one) (le_refl one) ux um)
  have t3 := bounded_product _ _ _ _ _ _ (le_refl one) (le_refl one) hκ um
  have s12 := bounded_sum _ _ _ _ _ _ h11 hQ11 t1 t2
  have all := bounded_sum _ _ _ _ _ _ (positive_product _ _ h11 hQ11) h11 s12 t3
  unfold regular
  exact bound_congr (.eqRefl _) (by ipra_ring) (by ipra_ring) all

#print axioms positive_reciprocal
#print axioms unit_interval
#print axioms factor_positive
#print axioms factor_upper
#print axioms factor_lower
#print axioms regular_bounded

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ReferenceModelReal
