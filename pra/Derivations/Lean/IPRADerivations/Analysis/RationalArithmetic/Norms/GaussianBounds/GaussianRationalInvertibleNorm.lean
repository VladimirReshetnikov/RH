import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerAlgebra

/-!
# Inverses and cancellation for Gaussian rationals

The identity `a * b = 1` lets us cancel either factor when comparing
canonical points. The factor and its inverse may have arbitrary codes.
This also lets us reflect an inequality between squared norms through
multiplication by `b`, even for a raw or negative scalar.

A nonzero canonical point has positive norm numerator, so its computed
reciprocal supplies the required inverse.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis

open_ipra
open GaussianRationalHorner (qmul qzero canonical canonical_unique positive_product represents represents_congr)
open GaussianRationalSyntheticDivision (qone qmul_congr qzero_canonical qmul_zero_right)
open GaussianRationalMetric (qnormSq)
open GaussianRationalL1 (rawGaussian rawDen raw_represents raw_den_positive)
open GaussianRationalReciprocal (normNumerator reciprocal reciprocal_identity)
open RationalArithmetic (multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace GaussianRationalInvertibleNorm

theorem norm_nonnegative (a : PTm n) : Γ ⊢[PRAAx]
    le (RationalSupMetric.numeratorOf (qnormSq a)).neg (RationalSupMetric.numeratorOf (qnormSq a)).pos :=
  GaussianRationalL1.nonnegative_of_representation _ _ _
    (positive_product _ _ (raw_den_positive a) (raw_den_positive a))
    (GaussianRationalMetric.qnormSq_represents _ _ _ (raw_den_positive a) (raw_represents a))

theorem qmul_roundtrip (a b u : PTm n) (hInverse : Γ ⊢[PRAAx] qmul a b ≐ qone)
    (hu : Γ ⊢[PRAAx] canonical u) : Γ ⊢[PRAAx] qmul a (qmul b u) ≐ u :=
  (GaussianReciprocalHorner.qmul_associative a b u).eqSymm.eqTrans
    ((qmul_congr hInverse (.eqRefl _)).eqTrans
      ((GaussianRationalPowerAlgebra.qmul_commutative qone u).eqTrans
        (GaussianReciprocalHorner.qmul_one_right u hu)))

/-- A computed inverse cancels a factor between canonical operands.
The factor and its inverse can both be raw codes. -/
theorem qmul_cancel_of_inverse (a u x y : PTm n)
    (inv : Γ ⊢[PRAAx] qmul a u ≐ qone)
    (hx : Γ ⊢[PRAAx] canonical x) (hy : Γ ⊢[PRAAx] canonical y)
    (heq : Γ ⊢[PRAAx] qmul a x ≐ qmul a y) : Γ ⊢[PRAAx] x ≐ y := by
  have left := (GaussianRationalPowerAlgebra.qmul_commutative u a).eqTrans inv
  exact (qmul_roundtrip u a x left hx).eqSymm.eqTrans
    ((qmul_congr (.eqRefl u) heq).eqTrans (qmul_roundtrip u a y left hy))

theorem inverse_unique (a u v : PTm n)
    (hu : Γ ⊢[PRAAx] canonical u) (hv : Γ ⊢[PRAAx] canonical v)
    (hU : Γ ⊢[PRAAx] qmul a u ≐ qone) (hV : Γ ⊢[PRAAx] qmul a v ≐ qone) :
    Γ ⊢[PRAAx] u ≐ v :=
  qmul_cancel_of_inverse a u u v hU hu hv (hU.eqTrans hV.eqSymm)

theorem reciprocal_roundtrip (a x : PTm n)
    (ha : Γ ⊢[PRAAx] le one (normNumerator a)) (hx : Γ ⊢[PRAAx] canonical x) :
    Γ ⊢[PRAAx] qmul (reciprocal a) (qmul a x) ≐ x :=
  qmul_roundtrip _ _ _ ((GaussianRationalPowerAlgebra.qmul_commutative _ _).eqTrans
    (reciprocal_identity a ha)) hx

theorem norm_roundtrip (a b u : PTm n) (hInverse : Γ ⊢[PRAAx] qmul a b ≐ qone)
    (hu : Γ ⊢[PRAAx] canonical u) : Γ ⊢[PRAAx]
    multiply (qnormSq a) (qnormSq (qmul b u)) ≐ qnormSq u :=
  (GaussianRationalProductWitness.norm_multiply a (qmul b u)).eqSymm.eqTrans
    (GaussianRationalProductWitness.qnormSq_congr (qmul_roundtrip a b u hInverse hu))

theorem commute_multiplier (a r c : PTm n) : Γ ⊢[PRAAx]
    multiply a (multiply r c) ≐ multiply r (multiply a c) :=
  (RationalAlgebra.multiply_associative a r c).eqSymm.eqTrans
    ((RationalAlgebra.multiply_congr (RationalAlgebra.multiply_commutative a r) (.eqRefl _)).eqTrans
      (RationalAlgebra.multiply_associative r a c))

/-- The invertibility hypothesis is a genuine literal arithmetic identity.
The only order multiplication is by a derived nonnegative actual norm. -/
theorem reflect_contraction (a b u v r : PTm n)
    (hInverse : Γ ⊢[PRAAx] qmul a b ≐ qone)
    (hu : Γ ⊢[PRAAx] canonical u) (hv : Γ ⊢[PRAAx] canonical v)
    (h : Γ ⊢[PRAAx] RationalArgmin.rationalLE (qnormSq (qmul b u)) (multiply r (qnormSq (qmul b v)))) : Γ ⊢[PRAAx]
    RationalArgmin.rationalLE (qnormSq u) (multiply r (qnormSq v)) := by
  have scaled := RationalArithmetic.multiply_monotone _ _ _ (norm_nonnegative (Γ := Γ) a) h
  have left := norm_roundtrip a b u hInverse hu
  have right : Γ ⊢[PRAAx] multiply (qnormSq a) (multiply r (qnormSq (qmul b v))) ≐ multiply r (qnormSq v) :=
    (commute_multiplier _ _ _).eqTrans (RationalAlgebra.multiply_congr (.eqRefl _) (norm_roundtrip a b v hInverse hv))
  exact RationalArgmin.rationalLE_congr left right scaled

/-- Forward transport uses no inverse, positivity, or canonical-input guard. -/
theorem preserve_contraction (b u v r : PTm n)
    (h : Γ ⊢[PRAAx] RationalArgmin.rationalLE (qnormSq u) (multiply r (qnormSq v))) : Γ ⊢[PRAAx]
    RationalArgmin.rationalLE (qnormSq (qmul b u)) (multiply r (qnormSq (qmul b v))) := by
  have scaled := RationalArithmetic.multiply_monotone _ _ _ (norm_nonnegative (Γ := Γ) b) h
  exact RationalArgmin.rationalLE_congr (GaussianRationalProductWitness.norm_multiply b u).eqSymm
    ((commute_multiplier _ _ _).eqTrans
      (RationalAlgebra.multiply_congr (.eqRefl _) (GaussianRationalProductWitness.norm_multiply b v).eqSymm)) scaled

theorem rational_inverse_roundtrip_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
    (qmul (var 0) (var 1) ≐ qone ⟶ canonical (var 2) ⟶ qmul (var 0) (qmul (var 1) (var 2)) ≐ var 2) :=
  closeUniv 3 (.impI (.impI (qmul_roundtrip _ _ _ Prf.hyp1 Prf.hyp0)))
theorem rational_invertible_contraction_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (qmul (var 0) (var 1) ≐ qone ⟶ canonical (var 2) ⟶ canonical (var 3) ⟶
      RationalArgmin.rationalLE (qnormSq (qmul (var 1) (var 2))) (multiply (var 4) (qnormSq (qmul (var 1) (var 3)))) ⟶
        RationalArgmin.rationalLE (qnormSq (var 2)) (multiply (var 4) (qnormSq (var 3)))) :=
  closeUniv 5 (.impI (.impI (.impI (.impI (reflect_contraction _ _ _ _ _ Prf.hyp0.wk.wk.wk Prf.hyp0.wk.wk Prf.hyp1 Prf.hyp0)))))
theorem rational_scaled_contraction_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (RationalArgmin.rationalLE (qnormSq (var 1)) (multiply (var 3) (qnormSq (var 2))) ⟶
      RationalArgmin.rationalLE (qnormSq (qmul (var 0) (var 1))) (multiply (var 3) (qnormSq (qmul (var 0) (var 2))))) :=
  closeUniv 4 (.impI (preserve_contraction _ _ _ _ Prf.hyp0))

end GaussianRationalInvertibleNorm

/-! ## Cancellation from a nonzero canonical code

The positive norm supplies the inverse without any hypothesis about roots.
These statements keep their original qualified names. -/

namespace GaussianRationalFiniteRoots

/-- A zero represented Gaussian numerator gives literal zero for a canonical code. -/
theorem canonical_zero_of_represented_norm_zero (q g E : PTm n) (hq : Γ ⊢[PRAAx] canonical q)
    (hE : Γ ⊢[PRAAx] le one E) (h : Γ ⊢[PRAAx] represents q g E)
    (h0 : Γ ⊢[PRAAx] ComplexLogarithmRemainder.normSq g ≐ zero) : Γ ⊢[PRAAx] q ≐ qzero := by
  have values := GaussianProductNorm.norm_zero_values g h0
  have same : Γ ⊢[PRAAx] GaussianRootAlgebra.equal g ComplexLogarithmRemainder.zeroCode := by
    apply GaussianRootAlgebra.equal_of_values
    · exact values.1.trans GaussianRootAlgebra.re_zero.symm
    · exact values.2.trans GaussianRootAlgebra.im_zero.symm
  exact canonical_unique q qzero ComplexLogarithmRemainder.zeroCode E hq qzero_canonical hE
    (represents_congr (.eqRefl _) same (.eqRefl _) h) (GaussianRationalHorner.zero_represents _)

/-- Any represented numerator of a nonzero canonical Gaussian rational has norm square at least one. -/
theorem norm_positive_of_nonzero_representation (q g E : PTm n) (hq : Γ ⊢[PRAAx] canonical q)
    (hE : Γ ⊢[PRAAx] le one E) (h : Γ ⊢[PRAAx] represents q g E)
    (hne : Γ ⊢[PRAAx] neg (q ≐ qzero)) : Γ ⊢[PRAAx] le one (ComplexLogarithmRemainder.normSq g) := by
  let k := ComplexLogarithmRemainder.normSq g
  refine .orE (zero_or_succ k) ?_ ?_
  · exact .botE _ (.impE hne.wk (canonical_zero_of_represented_norm_zero q g E hq.wk hE.wk h.wk Prf.hyp0))
  · exact Order.zero_lt_of_eq_succ Prf.hyp0

/-- A proved zero norm determines the actual zero field value. Original
canonicality is required only for this literal code recovery. -/
theorem canonical_zero_of_norm_zero (q : PTm n) (hq : Γ ⊢[PRAAx] canonical q)
    (h0 : Γ ⊢[PRAAx] normNumerator q ≐ zero) : Γ ⊢[PRAAx] q ≐ qzero :=
  canonical_zero_of_represented_norm_zero q (rawGaussian q) (rawDen q) hq (raw_den_positive q) (raw_represents q) h0

theorem norm_positive_of_nonzero (q : PTm n) (hq : Γ ⊢[PRAAx] canonical q)
    (hne : Γ ⊢[PRAAx] neg (q ≐ qzero)) : Γ ⊢[PRAAx] le one (normNumerator q) :=
  norm_positive_of_nonzero_representation q (rawGaussian q) (rawDen q) hq (raw_den_positive q) (raw_represents q) hne

end GaussianRationalFiniteRoots

namespace GaussianProductCancellation

theorem qmul_cancel_left (a x y : PTm n)
    (ha : Γ ⊢[PRAAx] canonical a)
    (hx : Γ ⊢[PRAAx] canonical x)
    (hy : Γ ⊢[PRAAx] canonical y)
    (hne : Γ ⊢[PRAAx] neg (a ≐ qzero))
    (heq : Γ ⊢[PRAAx] qmul a x ≐ qmul a y) :
    Γ ⊢[PRAAx] x ≐ y :=
  GaussianRationalInvertibleNorm.qmul_cancel_of_inverse a (reciprocal a) x y
    (reciprocal_identity a (GaussianRationalFiniteRoots.norm_positive_of_nonzero a ha hne)) hx hy heq

end GaussianProductCancellation

namespace GaussianRationalFiniteRoots

/-- Cancel a nonzero first factor by comparing with its product with zero. -/
theorem product_zero_reflect (d v : PTm n) (hd : Γ ⊢[PRAAx] canonical d)
    (hv : Γ ⊢[PRAAx] canonical v) (hne : Γ ⊢[PRAAx] neg (d ≐ qzero))
    (h0 : Γ ⊢[PRAAx] qmul d v ≐ qzero) : Γ ⊢[PRAAx] v ≐ qzero :=
  GaussianProductCancellation.qmul_cancel_left d v qzero hd hv qzero_canonical hne
    (h0.eqTrans (qmul_zero_right d).eqSymm)

end GaussianRationalFiniteRoots

end LeanProofs.IPRA.Analysis
