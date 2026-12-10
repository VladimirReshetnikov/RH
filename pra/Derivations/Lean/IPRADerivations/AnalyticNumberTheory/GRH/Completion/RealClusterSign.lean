import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianPositiveRealArithmetic
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianCoordinateRadius
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalReciprocal
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianReconstructionRoots

/-!
# Real parts of Gaussian rationals: the sign of `re (1/q)`

In the reference proof the residue at a real point `a` is read off on real `x > a`
(`Lib/Analytic/Landau.lean`, lines 194–199): `(x − a)·Ψ(x) ≥ 0`. For a finite root sum
`Σ 1/(x − r)` the corresponding fact is about real parts: for a real point `x` and a root `r` with
`re r ≤ x`, `re (1/(x − r)) = (x − re r)/|x − r|² ≥ 0`, whatever the imaginary part of `r` and
whatever its distance to `x`.

A Gaussian rational `q` is a pair of rational codes; its real part is the code `fstT q`, and
`GaussianPositiveRealArithmetic.sign (fstT q)` says `re q ≥ 0` (the decoded numerator is
nonnegative).

* `numerator_value`, `sign_of_value`: the sign of a rational code against a representation
  `numerator/denominator` with a natural numerator.
* `zero_le_of_sign`: `re q ≥ 0` as the order `0 ≤ re q` (`RationalArgmin.rationalLE`).
* `real_part_floor`, `real_part_ceiling`: `|q| ≤ A/B` gives `0 ≤ re q + A/B` and `re q ≤ 0 + A/B`
  (`RationalValueBounds.upper`).
* `axis_imaginary`: a value on the real axis has imaginary numerator of absolute value zero.
* `reciprocal_real_sign`: `re q ≥ 0` gives `re (1/q) ≥ 0`, for the actual reciprocal program
  (at `q = 0` the program returns zero).
* `difference_sign`: `re r ≤ re x` gives `re (x − r) ≥ 0`.
* `real_part_helpful`: `re (x − r) ≥ 0` gives `re (1/(x − r)) ≥ 0`; `real_part_helpful_of_order`
  is the same from `re r ≤ re x`. The point `x` need not be real.

Hypotheses: exactly those in the signatures. Nothing about root lists, sums or windows is proved
here.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RealClusterSign

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_scale)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalArgmin (rationalLE)
open RationalValueBounds (upper upper_of_radius radius_symmetric)
open RationalGaussianEmbedding (axis scalarZero)
open GaussianRationalHorner (qzero positive_product)
open GaussianRationalMetric (qsub qnegative bounded)
open GaussianRationalReciprocal (reciprocal inverseNumerator inverseDenominator)
open GaussianRationalL1 (rawDen rawGaussian)
open GaussianPositiveRealArithmetic (sign numerator natural_representation sign_congr)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The witness of an integer inequality, as an opaque term. -/
theorem zle_witness {u v : ZT n} (h : Γ ⊢[PRAAx] zle u v) :
    ∃ t : PTm n, ZT.toZ Γ u + 𝔞 t = ZT.toZ Γ v := ⟨_, zle_toZ h⟩

/-- The numerator of a nonnegative rational code is the natural number `numerator a`. -/
theorem numerator_value (a : PTm n) (ha : Γ ⊢[PRAAx] sign a) :
    ZT.toZ Γ (numeratorOf a) = 𝔞 (numerator a) := by
  have e := natEq (eq_add_of_le ha)
  simp only [Q.mk_add, map_add] at e
  simp only [numerator]
  rw [toZ_def]
  linear_combination e

/-- A rational code with a representation `N/D`, `N` natural, is nonnegative. -/
theorem sign_of_value (r : PTm n) (a : ZT n) (D N : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hr : Γ ⊢[PRAAx] RationalArithmetic.represents r a D) (ha : ZT.toZ Γ a = 𝔞 N) :
    Γ ⊢[PRAAx] sign r :=
  GaussianRationalL1.nonnegative_of_representation r N D hD
    (GaussianRationalHorner.scalar_congr (.eqRefl _)
      (ZT.derive (by rw [ZT.toZ_ofNat]; exact ha)) (.eqRefl _) hr)

/-- `re q ≥ 0` as the order `0 ≤ re q`, with the real part of the zero code on the left. -/
theorem zero_le_of_sign (r : PTm n) (hr : Γ ⊢[PRAAx] sign r) :
    Γ ⊢[PRAAx] rationalLE (fstT (qzero : PTm n)) r := by
  refine RationalArithmetic.order_of_representations _ _ (ZT.ofNat zero) (ZT.ofNat (numerator r)) one
    (denominatorOf r) (RationalGaussianRealPart.real_zero_represents one)
    (natural_representation r hr) (le_refl one) (RationalArgmin.denominator_positive r) ?_
  refine zle_of_toZ (numerator r) ?_
  simp only [ZT.toZ_mul, ZT.toZ_ofNat]
  ipra_simps
  ring

/-- `|q| ≤ A/B` gives `0 ≤ re q + A/B`. -/
theorem real_part_floor (q A B : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] bounded q A B) : Γ ⊢[PRAAx] upper (fstT (qzero : PTm n)) (fstT q) A B :=
  upper_of_radius _ _ _ _ (radius_symmetric _ _ _ _
    (GaussianCoordinateRadius.coordinates q qzero A B hB
      ((GaussianReconstructionRoots.distance_zero_iff q A B hB).iffMpr h)).andE₁)

/-- `|q| ≤ A/B` gives `re q ≤ 0 + A/B`. -/
theorem real_part_ceiling (q A B : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] bounded q A B) : Γ ⊢[PRAAx] upper (fstT q) (fstT (qzero : PTm n)) A B :=
  upper_of_radius _ _ _ _
    (GaussianCoordinateRadius.coordinates q qzero A B hB
      ((GaussianReconstructionRoots.distance_zero_iff q A B hB).iffMpr h)).andE₁

/-- A value on the real axis has an imaginary numerator of absolute value zero. -/
theorem axis_imaginary (q : PTm n) (h : Γ ⊢[PRAAx] axis q) :
    Γ ⊢[PRAAx] zabs (numeratorOf (sndT q)) ≐ zero := by
  have hd : Γ ⊢[PRAAx] le one (denominatorOf (scalarZero : PTm n)) :=
    RationalArgmin.denominator_positive _
  have cross := ZT.toZ_eq (RationalGaussianEmbedding.rational_cross (sndT q) scalarZero h)
  have z := ZT.toZ_eq (RationalGaussianEmbedding.scalar_zero_represents (Γ := Γ) one)
  have e : ZT.toZ Γ (ZT.ofNat (denominatorOf (scalarZero : PTm n)) * numeratorOf (sndT q)) =
      ZT.toZ Γ (ZT.ofNat zero * numeratorOf (sndT q)) := by
    simp only [ZT.toZ_mul, ZT.toZ_ofNat] at cross z ⊢
    ipra_simps
    linear_combination cross - 𝔞 (denominatorOf (sndT q)) * z
  have a : Γ ⊢[PRAAx] denominatorOf (scalarZero : PTm n) * zabs (numeratorOf (sndT q)) ≐ zero :=
    (zabs_scale _ _).eqSymm.eqTrans ((zabs_congr e).eqTrans ((zabs_scale zero _).eqTrans (zero_mul _)))
  have b : Γ ⊢[PRAAx] le (zabs (numeratorOf (sndT q)))
      (denominatorOf (scalarZero : PTm n) * zabs (numeratorOf (sndT q))) := by
    ipra_le sl hd * 𝔞 (zabs (numeratorOf (sndT q)))
  exact (monus_zero _).eqSymm.eqTrans (le_congr (.eqRefl _) a b)

/-- **`re q ≥ 0` gives `re (1/q) ≥ 0`.** The real part of the reciprocal is
`rawDen·re(raw)/|raw|²`. -/
theorem reciprocal_real_sign (q : PTm n) (h : Γ ⊢[PRAAx] sign (fstT q)) :
    Γ ⊢[PRAAx] sign (fstT (reciprocal q)) := by
  have rep := (GaussianRationalHorner.ofGaussian_represents (Γ := Γ) (inverseNumerator q)
    (inverseDenominator q) (zero_lt_succ _)).andE₁
  have s := numerator_value (fstT q) h
  refine sign_of_value (fstT (reciprocal q)) _ (inverseDenominator q)
    (rawDen q * (numerator (fstT q) * denominatorOf (sndT q))) (zero_lt_succ _) rep ?_
  simp only [inverseNumerator, GaussianRootAlgebra.re_scale, GaussianRationalReciprocal.re_conjugate,
    rawGaussian, ComplexLogarithmRemainder.eval_re_code, ZT.toZ_mul, ZT.toZ_ofNat]
  ipra_simps
  linear_combination (𝔞 (rawDen q) * 𝔞 (denominatorOf (sndT q))) * s

/-- `re r ≤ re x` gives `re (x − r) ≥ 0`. -/
theorem difference_sign (x r : PTm n) (h : Γ ⊢[PRAAx] rationalLE (fstT r) (fstT x)) :
    Γ ⊢[PRAAx] sign (fstT (qsub x r)) := by
  have e1 : Γ ⊢[PRAAx] fstT (qsub x r) ≐
      RationalArithmetic.add (fstT x) (fstT (qnegative r)) := fst_pair _ _
  have e2 : Γ ⊢[PRAAx] fstT (qnegative r) ≐ RationalArithmetic.negative (fstT r) := fst_pair _ _
  have e := e1.eqTrans (RationalAlgebra.add_congr (.eqRefl (fstT x)) e2)
  have rep := RationalRepresentations.represents_add (Γ := Γ) (fstT x)
    (RationalArithmetic.negative (fstT r)) _ _ _ _
    (RationalRepresentations.represents_self (fstT x)) (RationalArithmetic.negative_value (fstT r))
  obtain ⟨t, ht⟩ := zle_witness (RationalArgmin.to_zle _ _ h)
  refine sign_congr e.eqSymm (sign_of_value _ _ _ t
    (positive_product _ _ (RationalArgmin.denominator_positive _)
      (RationalArgmin.denominator_positive _)) rep ?_)
  simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_neg, ZT.toZ_ofNat] at ht ⊢
  linear_combination -ht

/-- **A root to the left of `x` helps the sign**: `re (x − r) ≥ 0` gives `re (1/(x − r)) ≥ 0`. -/
theorem real_part_helpful (x r : PTm n) (h : Γ ⊢[PRAAx] sign (fstT (qsub x r))) :
    Γ ⊢[PRAAx] sign (fstT (reciprocal (qsub x r))) :=
  reciprocal_real_sign (qsub x r) h

/-- The same from the order of the real parts: `re r ≤ re x` gives `re (1/(x − r)) ≥ 0`. -/
theorem real_part_helpful_of_order (x r : PTm n) (h : Γ ⊢[PRAAx] rationalLE (fstT r) (fstT x)) :
    Γ ⊢[PRAAx] sign (fstT (reciprocal (qsub x r))) :=
  real_part_helpful x r (difference_sign x r h)

#print axioms reciprocal_real_sign
#print axioms real_part_helpful
#print axioms real_part_helpful_of_order
#print axioms axis_imaginary

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RealClusterSign
