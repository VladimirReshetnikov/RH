import IPRADerivations.Analysis.Polynomials.Taylor.GaussianRational.GaussianRationalFirstOrderPolynomial
import IPRADerivations.Analysis.Polynomials.Coefficients.GaussianRationalCoefficientScaling
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalInverseQuadraticAlgebra
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalQuotientPerturbation
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalWeightedApartness

/-! Cancel the removable factor in the centered prime-remainder transform
at the level of the actual finite rational polynomials. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCenteredQuotient

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (qadd qmul canonical evaluate horner_canonical positive_product)
open GaussianRationalMetric (qsub bounded distanceBounded)
open GaussianRationalReciprocal (qone reciprocal bound_congr bounded_product_one bounded_difference_one bounded_sum bounded_product_one_right)
open GaussianRationalLowerBounds (lower reciprocal_identity_of_lower inverse_bound lower_congr product_lower)
open GaussianRationalWeightedApartness (lower_after_relative_error lower_of_near_unit)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr qadd_sub_cancel)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalPowerAlgebra (qmul_commutative qmul_shuffle)
open GaussianReciprocalHorner (qmul_associative qmul_one_right qadd_commutative)
open GaussianRationalRoundedPower (multiplication_difference)
open GaussianRationalSumAlgebra (qadd_associative)
open GaussianRationalQuotientPerturbation (quotient)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def shiftedDenominator (t q : PTm n) : PTm n := qmul (qadd qone t) q

def centeredNumerator (p₀ p₁ q q₀ q₁ : PTm n) : PTm n := qsub (qmul p₁ q₀) (qmul p₀ (qadd q₁ q))

/-- The rational quotient after cancellation of the shift factor. -/
def germ (t p₀ p₁ q q₀ q₁ : PTm n) : PTm n :=
  qmul (centeredNumerator p₀ p₁ q q₀ q₁) (qmul (reciprocal (shiftedDenominator t q)) (reciprocal q₀))

private theorem left_increment (a t b c : PTm n) :
    Γ ⊢[PRAAx] qmul (qadd a (qmul t b)) c ≐ qadd (qmul a c) (qmul t (qmul b c)) :=
  (qmul_commutative _ _).eqTrans ((qmul_add c a _).eqTrans
    (qadd_congr (qmul_commutative _ _) ((qmul_commutative _ _).eqTrans (qmul_associative _ _ _))))

private theorem den_increment (t q q₀ q₁ : PTm n) (hcanon : Γ ⊢[PRAAx] canonical q)
    (h : Γ ⊢[PRAAx] q ≐ qadd q₀ (qmul t q₁)) :
    Γ ⊢[PRAAx] shiftedDenominator t q ≐ qadd q₀ (qmul t (qadd q₁ q)) := by
  unfold shiftedDenominator
  have start := (qmul_commutative (Γ := Γ) (qadd qone t) q).eqTrans (qmul_add q qone t)
  have half := qadd_congr ((qmul_one_right q hcanon).eqTrans h) (qmul_commutative q t)
  exact start.eqTrans (half.eqTrans ((qadd_associative _ _ _).eqTrans
    (qadd_congr (.eqRefl _) (qmul_add t q₁ q).eqSymm)))

/-- The centered numerator is divided by the shift in exact object
arithmetic, including the case of zero shift. -/
theorem centered_factor (t p p₀ p₁ q q₀ q₁ : PTm n)
    (hcanon : Γ ⊢[PRAAx] canonical q)
    (hp : Γ ⊢[PRAAx] p ≐ qadd p₀ (qmul t p₁))
    (hq : Γ ⊢[PRAAx] q ≐ qadd q₀ (qmul t q₁)) :
    Γ ⊢[PRAAx] qsub (qmul p q₀) (qmul p₀ (shiftedDenominator t q)) ≐
      qmul t (centeredNumerator p₀ p₁ q q₀ q₁) := by
  let a := qmul p₀ q₀
  let b := qmul t (qmul p₁ q₀)
  let c := qmul t (qmul p₀ (qadd q₁ q))
  have left : Γ ⊢[PRAAx] qmul p q₀ ≐ qadd a b :=
    (qmul_congr hp (.eqRefl _)).eqTrans (left_increment p₀ t p₁ q₀)
  have right : Γ ⊢[PRAAx] qmul p₀ (shiftedDenominator t q) ≐ qadd a c :=
    (qmul_commutative _ _).eqTrans (((qmul_congr (den_increment t q q₀ q₁ hcanon hq) (.eqRefl _)).eqTrans
      (left_increment q₀ t (qadd q₁ q) p₀)).eqTrans
      (qadd_congr (qmul_commutative _ _) (qmul_congr (.eqRefl _) (qmul_commutative _ _))))
  exact (qsub_congr left right).eqTrans ((GaussianRationalInverseQuadraticAlgebra.subtract_sum (qadd a b) a c).eqSymm.eqTrans
    ((qsub_congr (qadd_sub_cancel a b (GaussianRationalHorner.qmul_canonical _ _)) (.eqRefl _)).eqTrans
    (multiplication_difference t _ _)))

private theorem divide_cross_product (p p₀ Q Q₀ B D : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (hQ : Γ ⊢[PRAAx] lower Q one B) (hQ₀ : Γ ⊢[PRAAx] lower Q₀ one D) :
    Γ ⊢[PRAAx] qmul (qsub (qmul p Q₀) (qmul p₀ Q)) (qmul (reciprocal Q) (reciprocal Q₀)) ≐
      qsub (quotient p Q) (quotient p₀ Q₀) := by
  let u := reciprocal Q
  let v := reciprocal Q₀
  let I := qmul u v
  have hu : Γ ⊢[PRAAx] qmul Q u ≐ qone := reciprocal_identity_of_lower Q one B (le_refl _) hB hQ
  have hv : Γ ⊢[PRAAx] qmul Q₀ v ≐ qone := reciprocal_identity_of_lower Q₀ one D (le_refl _) hD hQ₀
  have left : Γ ⊢[PRAAx] qmul (qmul p Q₀) I ≐ quotient p Q :=
    (qmul_shuffle p Q₀ u v).eqTrans
      ((qmul_congr (.eqRefl _) hv).eqTrans (qmul_one_right _ (GaussianRationalHorner.qmul_canonical _ _)))
  have right : Γ ⊢[PRAAx] qmul (qmul p₀ Q) I ≐ quotient p₀ Q₀ :=
    (qmul_congr (.eqRefl _) (qmul_commutative u v)).eqTrans
      ((qmul_shuffle p₀ Q v u).eqTrans
      ((qmul_congr (.eqRefl _) hu).eqTrans (qmul_one_right _ (GaussianRationalHorner.qmul_canonical _ _))))
  exact (qmul_commutative _ _).eqTrans ((multiplication_difference I _ _).eqSymm.eqTrans
    (qsub_congr ((qmul_commutative _ _).eqTrans left) ((qmul_commutative _ _).eqTrans right)))

/-- The finite germ is the centered quotient divided by the original
shift, expressed without an inverse of that shift. -/
theorem germ_factor (t p p₀ p₁ q q₀ q₁ B D : PTm n)
    (hcanon : Γ ⊢[PRAAx] canonical q)
    (hp : Γ ⊢[PRAAx] p ≐ qadd p₀ (qmul t p₁))
    (hq : Γ ⊢[PRAAx] q ≐ qadd q₀ (qmul t q₁))
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (hQ : Γ ⊢[PRAAx] lower (shiftedDenominator t q) one B) (hQ₀ : Γ ⊢[PRAAx] lower q₀ one D) :
    Γ ⊢[PRAAx] qmul t (germ t p₀ p₁ q q₀ q₁) ≐
      qsub (quotient p (shiftedDenominator t q)) (quotient p₀ q₀) := by
  have h := centered_factor t p p₀ p₁ q q₀ q₁ hcanon hp hq
  exact (qmul_associative _ _ _).eqSymm.eqTrans ((qmul_congr h.eqSymm (.eqRefl _)).eqTrans
    (divide_cross_product p p₀ _ _ B D hB hD hQ hQ₀))

/-- The bound on the regularized observations has no inverse-shift
cost. It uses the finite two polynomial divided differences instead. -/
theorem germ_bound (t p₀ p₁ q q₀ q₁ M B D : PTm n)
    (hp₀ : Γ ⊢[PRAAx] bounded p₀ M one) (hp₁ : Γ ⊢[PRAAx] bounded p₁ M one)
    (hq : Γ ⊢[PRAAx] bounded q M one) (hq₀ : Γ ⊢[PRAAx] bounded q₀ M one)
    (hq₁ : Γ ⊢[PRAAx] bounded q₁ M one)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (hQ : Γ ⊢[PRAAx] lower (shiftedDenominator t q) one B) (hQ₀ : Γ ⊢[PRAAx] lower q₀ one D) :
    Γ ⊢[PRAAx] bounded (germ t p₀ p₁ q q₀ q₁) (num 3*(M*M)*(B*D)) one := by
  have sum : Γ ⊢[PRAAx] bounded (qadd q₁ q) (M+M) one :=
    bound_congr (.eqRefl _) (by ipra_ring) (one_mul one) (bounded_sum _ _ _ _ _ _ (le_refl one) (le_refl one) hq₁ hq)
  have numBound := bounded_difference_one (bounded_product_one hp₁ hq₀) (bounded_product_one hp₀ sum)
  have invs := bounded_product_one (inverse_bound _ one B (le_refl _) hB hQ)
    (inverse_bound _ one D (le_refl _) hD hQ₀)
  exact bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _) (bounded_product_one numBound invs)

/-- The center bound `1/D` persists at every shift of radius at most
`1/(2D(M+1))`, where `M` bounds the finite denominator divided difference. -/
theorem shifted_denominator_lower (t q q₀ q₁ M D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (htc : Γ ⊢[PRAAx] canonical t)
    (ht : Γ ⊢[PRAAx] bounded t one (two*D*succ M))
    (h₁ : Γ ⊢[PRAAx] bounded q₁ M one)
    (h : Γ ⊢[PRAAx] q ≐ qadd q₀ (qmul t q₁))
    (h₀ : Γ ⊢[PRAAx] lower q₀ one D) :
    Γ ⊢[PRAAx] lower (shiftedDenominator t q) one (num 8*D) := by
  let d := two*D
  let E := d*succ M
  have hd : Γ ⊢[PRAAx] le one d := positive_product _ _ Common.one_le_two hD
  have hE : Γ ⊢[PRAAx] le one E := positive_product _ _ hd (Common.one_le_succ _)
  have dif : Γ ⊢[PRAAx] qsub q q₀ ≐ qmul t q₁ :=
    (qsub_congr h (.eqRefl _)).eqTrans (qadd_sub_cancel q₀ _ (GaussianRationalHorner.qmul_canonical _ _))
  have dist : Γ ⊢[PRAAx] distanceBounded q q₀ M E :=
    bound_congr dif.eqSymm (one_mul _) (.eqRefl _) (bounded_product_one_right hE ht h₁)
  have small : Γ ⊢[PRAAx] distanceBounded q q₀ one d :=
    distance_radius_mono q q₀ M E one d hE hd
      (le_congr (mul_comm _ _) (one_mul _).eqSymm (mul_le_mul_left d (le_succ_self M))) dist
  have paid : Γ ⊢[PRAAx] lower q one d :=
    lower_after_relative_error q₀ q one D one hD (le_refl one) h₀
      (distance_congr (.eqRefl _) (.eqRefl _) (one_mul one).eqSymm (.eqRefl _)
        (distance_symmetric q q₀ one d hd small))
  have unitNear : Γ ⊢[PRAAx] distanceBounded (qadd qone t) qone one E :=
    bound_congr (qadd_sub_cancel qone t htc).eqSymm (.eqRefl _) (.eqRefl _) ht
  have h₂ : Γ ⊢[PRAAx] le two E :=
    le_trans (le_congr (Common.mul_one_right two) (.eqRefl _) (mul_le_mul_left two hD))
      (le_congr (Common.mul_one_right d) (.eqRefl _) (mul_le_mul_left d (Common.one_le_succ M)))
  have reserve : Γ ⊢[PRAAx] le (one*num 4) (num 3*E) :=
    le_trans (le_of_eq_add (d := two) (by ipra_ring)) (mul_le_mul_left (num 3) h₂)
  have unitLower := lower_of_near_unit _ (distance_radius_mono _ _ one E (num 3) (num 4) hE
    (Common.one_le_succ (num 3)) reserve unitNear)
  exact lower_congr (.eqRefl _) (one_mul one) (by unfold d; ipra_ring)
    (product_lower _ _ _ _ _ _ (Common.one_le_succ (num 3)) hd unitLower paid)

/-- Use the literal Horner evaluation of the synthetic quotient to form
an observation of the regularized transform. The center can be any
original rational query, including the translated query for `s = 1`. -/
def polynomialGerm (P Q center t dP dQ : PTm n) : PTm n :=
  let z := qadd center t
  germ t (evaluate P center) (evaluate (GaussianRationalSyntheticDivision.quotient P center dP) z)
    (evaluate Q z) (evaluate Q center) (evaluate (GaussianRationalSyntheticDivision.quotient Q center dQ) z)

private theorem polynomial_increment (C center t d : PTm n) (h : Γ ⊢[PRAAx] length C ≐ succ d) :
    let z := qadd center t
    Γ ⊢[PRAAx] evaluate C z ≐ qadd (evaluate C center)
      (qmul t (evaluate (GaussianRationalSyntheticDivision.quotient C center d) z)) := by
  intro z
  have e := GaussianRationalFirstOrderPolynomial.increment_identity C center t d h
  have c := GaussianRationalLinearProduct.add_sub_right (Γ := Γ) (evaluate C center) (evaluate C z)
    (horner_canonical _ _ _)
  exact c.eqSymm.eqTrans (qadd_congr (.eqRefl _) e)

theorem polynomial_germ_factor (P Q center t dP dQ B D : PTm n)
    (hP : Γ ⊢[PRAAx] length P ≐ succ dP) (hQ : Γ ⊢[PRAAx] length Q ≐ succ dQ)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (hshift : Γ ⊢[PRAAx] lower (shiftedDenominator t (evaluate Q (qadd center t))) one B)
    (hcenter : Γ ⊢[PRAAx] lower (evaluate Q center) one D) :
    Γ ⊢[PRAAx] qmul t (polynomialGerm P Q center t dP dQ) ≐
      qsub (quotient (evaluate P (qadd center t)) (shiftedDenominator t (evaluate Q (qadd center t))))
        (quotient (evaluate P center) (evaluate Q center)) := by
  exact germ_factor _ _ _ _ _ _ _ B D (horner_canonical _ _ _)
    (polynomial_increment P center t dP hP) (polynomial_increment Q center t dQ hQ) hB hD hshift hcenter

/-- At the explicit center radius, the regularized observation and its
exact recovered quotient use only the denominator margin at the center. -/
theorem polynomial_germ_at_radius (P Q center t dP dQ M D : PTm n)
    (hP : Γ ⊢[PRAAx] length P ≐ succ dP) (hQ : Γ ⊢[PRAAx] length Q ≐ succ dQ)
    (htc : Γ ⊢[PRAAx] canonical t) (hD : Γ ⊢[PRAAx] le one D)
    (ht : Γ ⊢[PRAAx] bounded t one (two*D*succ M))
    (hcenter : Γ ⊢[PRAAx] lower (evaluate Q center) one D) :
    let z := qadd center t
    let p₀ := evaluate P center
    let q₀ := evaluate Q center
    let p₁ := evaluate (GaussianRationalSyntheticDivision.quotient P center dP) z
    let q₁ := evaluate (GaussianRationalSyntheticDivision.quotient Q center dQ) z
    (Γ ⊢[PRAAx] bounded p₀ M one) → (Γ ⊢[PRAAx] bounded p₁ M one) →
    (Γ ⊢[PRAAx] bounded (evaluate Q z) M one) → (Γ ⊢[PRAAx] bounded q₀ M one) →
    (Γ ⊢[PRAAx] bounded q₁ M one) →
    (Γ ⊢[PRAAx] (qmul t (polynomialGerm P Q center t dP dQ) ≐
      qsub (quotient (evaluate P z) (shiftedDenominator t (evaluate Q z))) (quotient p₀ q₀)) ⋏
      bounded (polynomialGerm P Q center t dP dQ) (num 24*(M*M)*(D*D)) one) := by
  intro z p₀ q₀ p₁ q₁ hp₀ hp₁ hq hq₀ hq₁
  have paid := shifted_denominator_lower t (evaluate Q z) q₀ q₁ M D hD htc ht hq₁
    (polynomial_increment Q center t dQ hQ) hcenter
  have hB := positive_product (num 8) D (Common.one_le_succ (num 7)) hD
  exact .andI (polynomial_germ_factor P Q center t dP dQ (num 8*D) D hP hQ hB hD paid hcenter)
    (bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
      (germ_bound t p₀ p₁ (evaluate Q z) q₀ q₁ M (num 8*D) D hp₀ hp₁ hq hq₀ hq₁ hB hD paid hcenter))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCenteredQuotient
