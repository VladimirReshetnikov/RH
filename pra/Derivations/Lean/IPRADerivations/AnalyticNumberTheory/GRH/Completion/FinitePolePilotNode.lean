import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FinitePolePilotDecay

/-!
# One far node of a positive Laplace quadrature on the inner disk

A node of a finite Laplace quadrature contributes `w · E_J(z a)` to the Taylor polynomial of
order `J` at the displacement `z`, where `w ≥ 0` is its weight and `a ≥ 0` its Taylor argument.
This module compares the contribution at the real displacement `1/16` with the contribution at
the displacement one, for an arbitrary nonnegative real code `a` with `a ≥ 32 t`:

  `w · E_J(a/16) ≤ (2/2^t) · w · E_J(1·a)`                         (`weighted_decay`).

The argument `a` is any nonnegative Gaussian-rational code; it is read through the canonical
product `1 · a`, which is a fraction of two naturals (`fraction_form`), so
`FinitePolePilotDecay.contracted_prefix` applies with `r = 16`.

`explicit_radius` converts a domination by a nonnegative real into a norm bound by a natural
fraction.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinitePolePilotNode

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_multiply radius_congr radius_represents)
open GaussianEulerIncompleteFactorialDenominator (radius_rescale)
open GaussianPositiveExponentialOrder (radius_real_representation)
open GaussianPositiveExponentialTermBound (actual_positive_fraction positive_prefix)
open GaussianPositiveRadiusFiniteSum (boundBy)
open GaussianPositiveRealArithmetic (positive positive_multiply positive_one natural_representation)
open GaussianRationalExponentialTail (scalarPrefix)
open GaussianRationalFiniteSum (sum_index_congr)
open GaussianRationalHorner (canonical canonical_unique ofGaussian_canonical qmul qmul_canonical represents
  represents_congr positive_product)
open GaussianRationalMetric (bounded comparison_to_cleared)
open GaussianRationalPolynomialExponential (scalarBody)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qmul_congr qone)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open FinitePolePilotDecay (contracted_prefix scale_monotone)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalGaussianEmbedding (axis_roundtrip embed_from_representation)
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A nonnegative canonical real code is the fraction of its numerator and denominator. -/
theorem fraction_form (z : PTm n) (hz : Γ ⊢[PRAAx] positive z) (hc : Γ ⊢[PRAAx] canonical z) :
    Γ ⊢[PRAAx] z ≐ radiusPoint (GaussianPositiveRealArithmetic.numerator (fstT z)) (denominatorOf (fstT z)) := by
  let E := denominatorOf (fstT z)
  let A := GaussianPositiveRealArithmetic.numerator (fstT z)
  have hE : Γ ⊢[PRAAx] le one E := RationalArgmin.denominator_positive _
  have real := natural_representation (fstT z) hz.andE₂
  have read := (GaussianTranslatedNonconstant.recode_eq z hc).eqSymm.eqTrans (axis_roundtrip z hz.andE₁)
  have rep : Γ ⊢[PRAAx] represents z (radiusNumerator A) E :=
    represents_congr read.eqSymm (GaussianRootAlgebra.equal_refl _) (.eqRefl _)
      (embed_from_representation _ _ _ real)
  exact canonical_unique z (radiusPoint A E) (radiusNumerator A) E hc (ofGaussian_canonical _ _ hE) hE rep
    (radius_represents A E hE)

/-- A norm dominated by a nonnegative real `v ≤ R/D` is at most `R/D`. -/
theorem explicit_radius (z v R D : PTm n) (h : Γ ⊢[PRAAx] boundBy z v)
    (hD : Γ ⊢[PRAAx] le one D) (hle : Γ ⊢[PRAAx] rationalLE (fstT v) (fstT (radiusPoint R D))) :
    Γ ⊢[PRAAx] bounded z R D := by
  let E := denominatorOf (fstT v)
  let A := GaussianPositiveRealArithmetic.numerator (fstT v)
  have hE : Γ ⊢[PRAAx] le one E := RationalArgmin.denominator_positive _
  have comparison := comparison_to_cleared _ _ A R E D
    (natural_representation (fstT v) h.andE₁.andE₂) (radius_real_representation R D hD) hle
  exact bounded_radius_mono z A E R D hE hD (le_congr (mul_comm D A) (.eqRefl _) comparison) h.andE₂

/-- The contraction factor `1/16` of the inner disk. -/
def inner : PTm n := radiusPoint one (num 16)
ipra_subst inner [GaussianDominantPairAlgebra.subst_radiusPoint]

theorem inner_positive : Γ ⊢[PRAAx] positive (inner : PTm n) :=
  actual_positive_fraction one (num 16) (le_of_eq_add (d := num 15) (by ipra_ring))

/-- The decay factor `2/2^t`. -/
def gain (t : PTm n) : PTm n := radiusPoint two (unit t)
ipra_subst gain [GaussianDominantPairAlgebra.subst_radiusPoint,GaussianCoefficientNameBounds.subst_unit]

theorem gain_positive (t : PTm n) : Γ ⊢[PRAAx] positive (gain t) :=
  actual_positive_fraction two (unit t) (unit_positive t)

/-- `E_J(a/16) ≤ (2/2^t) · E_J(1·a)` for a nonnegative real `a ≥ 32t` and `J ≥ 2t`. -/
theorem node_decay (a t J : PTm n) (ha : Γ ⊢[PRAAx] positive a)
    (floor : Γ ⊢[PRAAx] rationalLE (fstT (radiusPoint (num 32*t) one)) (fstT a))
    (hJ : Γ ⊢[PRAAx] le (two*t) J) :
    Γ ⊢[PRAAx] rationalLE (fstT (scalarPrefix (qmul inner a) J))
      (fstT (qmul (gain t) (scalarPrefix (qmul qone a) J))) := by
  let Y := qmul qone a
  let α := GaussianPositiveRealArithmetic.numerator (fstT Y)
  let β := denominatorOf (fstT Y)
  let A := num 32*t
  have h16 : Γ ⊢[PRAAx] le one (num 16) := le_of_eq_add (d := num 15) (by ipra_ring)
  have hr : Γ ⊢[PRAAx] le two (num 16) := le_of_eq_add (d := num 14) (by ipra_ring)
  have hβ : Γ ⊢[PRAAx] le one β := RationalArgmin.denominator_positive _
  have hYc : Γ ⊢[PRAAx] canonical Y := qmul_canonical qone a
  have hYp : Γ ⊢[PRAAx] positive Y := positive_multiply _ _ positive_one ha
  have frac : Γ ⊢[PRAAx] Y ≐ radiusPoint α β := fraction_form Y hYp hYc
  have innerCanonical : Γ ⊢[PRAAx] canonical (inner : PTm n) := ofGaussian_canonical _ _ h16
  have viaY : Γ ⊢[PRAAx] qmul inner Y ≐ qmul inner a :=
    (qmul_associative inner qone a).eqSymm.eqTrans (qmul_congr (qmul_one_right inner innerCanonical) (.eqRefl a))
  have small : Γ ⊢[PRAAx] qmul inner a ≐ radiusPoint (one*α) (num 16*β) :=
    viaY.eqSymm.eqTrans ((qmul_congr (.eqRefl inner) frac).eqTrans (radius_multiply one (num 16) α β h16 hβ))
  have large : Γ ⊢[PRAAx] radiusPoint (num 16*(one*α)) (num 16*β) ≐ Y :=
    (radius_congr (by ipra_ring) (by ipra_ring)).eqTrans ((radius_rescale α β (num 16) hβ h16).eqTrans frac.eqSymm)
  have radiusCanonical : Γ ⊢[PRAAx] canonical (radiusPoint A one) := ofGaussian_canonical _ _ (le_refl one)
  have unitScale : Γ ⊢[PRAAx] qmul qone (radiusPoint A one) ≐ radiusPoint A one :=
    (qmul_commutative _ _).eqTrans (qmul_one_right _ radiusCanonical)
  have floorY : Γ ⊢[PRAAx] rationalLE (fstT (radiusPoint A one)) (fstT Y) :=
    rationalLE_congr (congrFst unitScale) (.eqRefl _)
      (scale_monotone qone (radiusPoint A one) a positive_one (actual_positive_fraction A one (le_refl one)) ha floor)
  have cleared : Γ ⊢[PRAAx] le (β*A) (α*one) :=
    comparison_to_cleared _ _ A α one β (radius_real_representation A one (le_refl one))
      (natural_representation (fstT Y) hYp.andE₂) floorY
  have hlow : Γ ⊢[PRAAx] le (two*t*(num 16*β)) (one*α) :=
    le_congr (by dsimp only [A]; ipra_ring) (by ipra_ring) cleared
  have main := contracted_prefix (one*α) (num 16*β) (num 16) t J (positive_product _ _ h16 hβ) hr hlow hJ
  exact rationalLE_congr (congrFst (sum_index_congr scalarBody (.eqRefl J) small.eqSymm))
    (congrFst (qmul_congr (.eqRefl (gain t)) (sum_index_congr scalarBody (.eqRefl J) large))) main

/-- The weighted form: `w · E_J(a/16) ≤ (2/2^t) · (w · E_J(1·a))` for `w ≥ 0`. -/
theorem weighted_decay (w a t J : PTm n) (hw : Γ ⊢[PRAAx] positive w) (ha : Γ ⊢[PRAAx] positive a)
    (floor : Γ ⊢[PRAAx] rationalLE (fstT (radiusPoint (num 32*t) one)) (fstT a))
    (hJ : Γ ⊢[PRAAx] le (two*t) J) :
    Γ ⊢[PRAAx] rationalLE (fstT (qmul w (scalarPrefix (qmul inner a) J)))
      (fstT (qmul (gain t) (qmul w (scalarPrefix (qmul qone a) J)))) := by
  let E := scalarPrefix (qmul inner a) J
  let F := scalarPrefix (qmul qone a) J
  have hE : Γ ⊢[PRAAx] positive E := positive_prefix _ J (positive_multiply _ _ inner_positive ha)
  have hF : Γ ⊢[PRAAx] positive F := positive_prefix _ J (positive_multiply _ _ positive_one ha)
  have scaled := scale_monotone w E (qmul (gain t) F) hw hE (positive_multiply _ _ (gain_positive t) hF)
    (node_decay a t J ha floor hJ)
  have swap : Γ ⊢[PRAAx] qmul w (qmul (gain t) F) ≐ qmul (gain t) (qmul w F) :=
    (qmul_associative w (gain t) F).eqSymm.eqTrans
      ((qmul_congr (qmul_commutative w (gain t)) (.eqRefl F)).eqTrans (qmul_associative (gain t) w F))
  exact rationalLE_congr (.eqRefl _) (congrFst swap) scaled

#print axioms weighted_decay

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinitePolePilotNode
