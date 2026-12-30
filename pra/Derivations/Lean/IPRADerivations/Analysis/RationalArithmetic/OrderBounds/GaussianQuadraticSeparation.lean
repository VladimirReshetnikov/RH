import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianSignedPoint
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerBounds
import IPRADerivations.Probability.Expectation

/-! A Gaussian rational whose square is within one half of a negative
integer separates the two signed coordinates of the quadratic lattice.
All estimates use the observed rational itself. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianQuadraticSeparation

open_ipra

open LeanProofs.IPRA.Probability.Expectation (four_mul_le)
open ComplexLogarithmRemainder (normSq)
open GaussianRationalHorner (qadd qmul positive_product)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianRationalLowerBounds (lower lower_from_representation)
open GaussianRationalMetric (bounded bounded_of_cleared bounded_to_cleared distanceBounded qnegative qsub)
open GaussianRationalNaturalScale (naturalPoint natural_point_add natural_point_mul natural_point_represents)
open GaussianRationalReciprocal (bound_congr bounded_difference_one bounded_product_one
  bounded_product_one_left bounded_product_one_right bounded_sum)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianSignedPoint (signedPoint signed_point_bounded signed_mul signed_cross signed_natural)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- It suffices to compare a positive proposed lower bound with all rational upper
bounds. The arithmetic mean of the proposed value and the squared norm divided
by that value gives a single sufficient test without taking a square root. -/
theorem lower_of_upper_tests (z A B : PTm n) (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (test : ∀ E D : PTm n, (Γ ⊢[PRAAx] le one D) → (Γ ⊢[PRAAx] bounded z E D) →
      (Γ ⊢[PRAAx] le (A*D) (E*B))) :
    Γ ⊢[PRAAx] lower z A B := by
  let d := rawDen z
  let a := A*d
  let b := B*B*normSq (rawGaussian z)
  have hd := raw_den_positive (Γ := Γ) z
  have pos : Γ ⊢[PRAAx] le one (two*a*(B*d)) :=
    positive_product _ _ (positive_product _ _ Common.one_le_two (positive_product _ _ hA hd))
      (positive_product _ _ hB hd)
  have cap : Γ ⊢[PRAAx] bounded z (a*a+b) (two*a*(B*d)) := by
    refine bounded_of_cleared _ _ _ _ _ hd pos (raw_represents z) ?_
    exact le_congr (by dsimp only [b]; ipra_ring) (.eqRefl _)
      (mul_le_mul_right (d*d) (four_mul_le (a*a) b))
  have paid := test (a*a+b) (two*a*(B*d)) pos cap
  refine lower_from_representation _ _ _ _ _ hd hB (raw_represents z) (Common.mul_cancel_le hB ?_)
  dsimp only [a,b,d] at paid
  ipra_le sl paid

theorem signed_square (p q : PTm n) :
    Γ ⊢[PRAAx] qmul (signedPoint p q) (signedPoint p q) ≐ naturalPoint (Common.ad p q*Common.ad p q) := by
  refine (signed_mul p q p q).eqTrans ((signed_cross ?_).eqTrans (signed_natural _))
  ipra_lc -natEq (Common.ad_sq (Γ := Γ) p q)

private theorem natural_clear {k E D : PTm n} (hD : Γ ⊢[PRAAx] le one D)
    (cap : Γ ⊢[PRAAx] bounded (naturalPoint k) E D) :
    Γ ⊢[PRAAx] le (k*D) E :=
  Common.le_of_sq_le (le_congr
    ((congrMul (.eqRefl _) (GaussianFieldTactics.normSq_scale_oneCode k)).eqTrans (by ipra_ring))
    (by ipra_ring) (bounded_to_cleared _ _ _ _ _ (le_refl one) hD (natural_point_represents k) cap))

/-- Correct the product with the other quadratic conjugate by the square error. -/
theorem norm_identity (w x y t : PTm n) :
    Γ ⊢[PRAAx] qadd (qmul (qadd x (qmul w y)) (qsub x (qmul w y)))
      (qmul (qmul y y) (qsub (qmul w w) (qnegative t))) ≐
      qadd (qmul x x) (qmul t (qmul y y)) := by
  ipra_gauss_eq

/-- At a pair of signed coordinates reaching radius r, any bound E/D
for their specialization forces r ≤ 2(1+M) E/D. -/
theorem signed_recovery (w d M r p q u v E D : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hr : Γ ⊢[PRAAx] le one r) (hD : Γ ⊢[PRAAx] le one D)
    (hw : Γ ⊢[PRAAx] bounded w M one)
    (square : Γ ⊢[PRAAx] distanceBounded (qmul w w) (qnegative (signedPoint d zero)) one two)
    (hx : Γ ⊢[PRAAx] le (Common.ad p q) r) (hy : Γ ⊢[PRAAx] le (Common.ad u v) r)
    (extreme : Γ ⊢[PRAAx] (Common.ad p q ≐ r) ⋎ (Common.ad u v ≐ r))
    (small : Γ ⊢[PRAAx] bounded (qadd (signedPoint p q) (qmul w (signedPoint u v))) E D) :
    Γ ⊢[PRAAx] le (r*D) (E*(two*(one+M))) := by
  have floor : Γ ⊢[PRAAx] le (r*r) (Common.ad p q*Common.ad p q+d*(Common.ad u v*Common.ad u v)) := by
    ipra_cases extreme as [first,second] with [hd]
    · exact le_congr (congrMul first first) (.eqRefl _) (le_add_right _ _)
    · have scale := le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (Common.ad u v*Common.ad u v) hd)
      exact le_congr (congrMul second second) (.eqRefl _) (le_trans scale (le_add_left _ _))
  have x := signed_point_bounded p q r hx
  have y := signed_point_bounded u v r hy
  have other := bounded_difference_one x (bounded_product_one hw y)
  have prod := bounded_product_one_right hD small other
  have err := bounded_product_one_left Common.one_le_two (bounded_product_one y y) square
  have read := (norm_identity (Γ := Γ) w (signedPoint p q) (signedPoint u v) (signedPoint d zero)).eqTrans
    ((qadd_congr (signed_square p q) ((qmul_congr (signed_natural d) (signed_square u v)).eqTrans
      (natural_point_mul _ _))).eqTrans (natural_point_add _ _))
  have total := bounded_sum _ _ _ _ _ _ hD Common.one_le_two prod err
  have paid := natural_clear (positive_product _ _ hD Common.one_le_two)
    (bound_congr read (.eqRefl _) (.eqRefl _) total)
  apply Common.mul_cancel_le hr
  ipra_le sl paid + sl (mul_le_mul_right (D*two) floor)

/-- The observed quadratic coefficient has magnitude at least r / (2(1+M)). -/
theorem signed_lower (w d M r p q u v : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hr : Γ ⊢[PRAAx] le one r)
    (hw : Γ ⊢[PRAAx] bounded w M one)
    (square : Γ ⊢[PRAAx] distanceBounded (qmul w w) (qnegative (signedPoint d zero)) one two)
    (hx : Γ ⊢[PRAAx] le (Common.ad p q) r) (hy : Γ ⊢[PRAAx] le (Common.ad u v) r)
    (extreme : Γ ⊢[PRAAx] (Common.ad p q ≐ r) ⋎ (Common.ad u v ≐ r)) :
    Γ ⊢[PRAAx] lower (qadd (signedPoint p q) (qmul w (signedPoint u v))) r (two*(one+M)) :=
  lower_of_upper_tests _ _ _ hr (positive_product _ _ Common.one_le_two (le_add_right one M))
    (fun E D hD => signed_recovery w d M r p q u v E D hd hr hD hw square hx hy extreme)

#print axioms lower_of_upper_tests
#print axioms signed_square
#print axioms norm_identity
#print axioms signed_recovery
#print axioms signed_lower

end LeanProofs.IPRA.Analysis.GaussianQuadraticSeparation
