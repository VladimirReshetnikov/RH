import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCenteredQuotient
import IPRADerivations.Analysis.Polynomials.Interpolation.GaussianRationalGridCoefficientEquality
import IPRADerivations.Analysis.Polynomials.Determinants.GaussianPolynomialDeterminantTerms

/-! The numerator and denominator polynomials obtained by canceling the
center displacement in the original prime-window transform. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderGermPolynomial

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate canonical qzero qadd qmul positive_product horner_canonical qmul_canonical)
open GaussianRationalMetric (qsub bounded)
open GaussianRationalReconstruction (qsub_zero_right)
open GaussianRationalSyntheticDivision (quotient_length division_evaluation qadd_congr qsub_congr qmul_congr canonicalCoefficients qone_canonical)
open GaussianRationalPolynomialBuffers (leftPad pad_length pad_evaluation appendZero append_length append_evaluation
  added added_length added_evaluation)
open GaussianRationalCoefficientScaling (scaled scaled_length evaluation_linearity qmul_add)
open GaussianRationalGridCoefficientEquality (difference difference_length difference_canonical difference_evaluation)
open GaussianPolynomialDeterminantTerms (scaled_canonical)
open GaussianRationalLinearProduct (qadd_commutative qadd_zero_right)
open GaussianRationalPowerAlgebra (qmul_commutative qmul_shuffle)
open GaussianRationalReciprocal (reciprocal reciprocal_canonical qone)
open GaussianReciprocalHorner (qmul_one_right qmul_associative)
open GaussianRationalLowerBounds (lower lower_congr reciprocal_identity_of_lower product_lower)
open PrimeRemainderCenteredQuotient (shiftedDenominator centeredNumerator germ shifted_denominator_lower)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def differenceQuotient (C degree : PTm n) : PTm n :=
  GaussianRationalSyntheticDivision.quotient C qzero degree

private def denominatorIncrement (Q dQ : PTm n) : PTm n :=
  added (leftPad (differenceQuotient Q dQ) one) Q (succ dQ)

/-- Finite coefficients of Q(0) P₁ - P(0) (Q₁ + Q), where P₁ and Q₁
are the exact synthetic divided differences at physical zero. -/
def numerator (P Q dP dQ : PTm n) : PTm n :=
  difference (leftPad (scaled (differenceQuotient P dP) (evaluate Q qzero)) (succ dQ))
    (leftPad (scaled (denominatorIncrement Q dQ) (evaluate P qzero)) dP) (dP+dQ)

private def unscaledDenominator (Q dQ : PTm n) : PTm n :=
  added (leftPad Q one) (appendZero Q) (succ (succ dQ))

/-- Finite coefficients of Q(0) (1+t) Q(t). The removed centered factor
is absent from this denominator. -/
def denominator (Q dQ : PTm n) : PTm n :=
  scaled (unscaledDenominator Q dQ) (evaluate Q qzero)

theorem numerator_length (P Q dP dQ : PTm n) :
    Γ ⊢[PRAAx] length (numerator P Q dP dQ) ≐ succ (dP+dQ) := difference_length _ _ _

theorem denominator_length (Q dQ : PTm n) :
    Γ ⊢[PRAAx] length (denominator Q dQ) ≐ succ (succ dQ) :=
  (scaled_length _ _).eqTrans (added_length _ _ _)

theorem numerator_canonical (P Q dP dQ : PTm n) :
    Γ ⊢[PRAAx] canonicalCoefficients (numerator P Q dP dQ) := difference_canonical _ _ _

theorem denominator_canonical (Q dQ : PTm n) :
    Γ ⊢[PRAAx] canonicalCoefficients (denominator Q dQ) := scaled_canonical _ _

theorem numerator_at (P Q dP dQ t : PTm n) (hQ : Γ ⊢[PRAAx] length Q ≐ succ dQ) :
    Γ ⊢[PRAAx] evaluate (numerator P Q dP dQ) t ≐
      centeredNumerator (evaluate P qzero) (evaluate (differenceQuotient P dP) t)
        (evaluate Q t) (evaluate Q qzero) (evaluate (differenceQuotient Q dQ) t) := by
  let A := differenceQuotient P dP
  let B := differenceQuotient Q dQ
  let F := leftPad B one
  let E := denominatorIncrement Q dQ
  let LC := scaled A (evaluate Q qzero)
  let RC := scaled E (evaluate P qzero)
  let C := leftPad LC (succ dQ)
  let D := leftPad RC dP
  have fLen : Γ ⊢[PRAAx] length F ≐ succ dQ :=
    (pad_length B one).eqTrans ((congrAdd (.eqRefl _) (quotient_length Q qzero dQ)).eqTrans (by ipra_ring))
  have eLen : Γ ⊢[PRAAx] length E ≐ succ dQ := added_length F Q _
  have cLen : Γ ⊢[PRAAx] length C ≐ succ (dP+dQ) :=
    (pad_length LC _).eqTrans
      ((congrAdd (.eqRefl _) ((scaled_length A _).eqTrans (quotient_length P qzero dP))).eqTrans (by ipra_ring))
  have dLen : Γ ⊢[PRAAx] length D ≐ succ (dP+dQ) :=
    (pad_length RC _).eqTrans ((congrAdd (.eqRefl _) ((scaled_length E _).eqTrans eLen)).eqTrans (by ipra_ring))
  have eAt : Γ ⊢[PRAAx] evaluate E t ≐ qadd (evaluate B t) (evaluate Q t) :=
    (added_evaluation F Q _ t fLen hQ).eqTrans (qadd_congr (pad_evaluation B one t) (.eqRefl _))
  have cAt : Γ ⊢[PRAAx] evaluate C t ≐ qmul (evaluate A t) (evaluate Q qzero) :=
    (pad_evaluation LC _ t).eqTrans ((evaluation_linearity A _ t).eqTrans (qmul_commutative _ _))
  have dAt : Γ ⊢[PRAAx] evaluate D t ≐ qmul (evaluate P qzero) (qadd (evaluate B t) (evaluate Q t)) :=
    (pad_evaluation RC _ t).eqTrans ((evaluation_linearity E _ t).eqTrans (qmul_congr (.eqRefl _) eAt))
  exact (difference_evaluation C D (dP+dQ) t cLen dLen).eqTrans (qsub_congr cAt dAt)

theorem denominator_at (Q dQ t : PTm n) (hQ : Γ ⊢[PRAAx] length Q ≐ succ dQ) :
    Γ ⊢[PRAAx] evaluate (denominator Q dQ) t ≐ qmul (shiftedDenominator t (evaluate Q t)) (evaluate Q qzero) := by
  let E := unscaledDenominator Q dQ
  let v := evaluate Q t
  have padLen : Γ ⊢[PRAAx] length (leftPad Q one) ≐ succ (succ dQ) :=
    (pad_length Q one).eqTrans ((congrAdd (.eqRefl _) hQ).eqTrans (by ipra_ring))
  have addLen : Γ ⊢[PRAAx] length (appendZero Q) ≐ succ (succ dQ) := (append_length Q).eqTrans (congrSucc hQ)
  have vCan : Γ ⊢[PRAAx] canonical v := horner_canonical _ _ _
  have dist : Γ ⊢[PRAAx] qmul v (qadd qone t) ≐ qadd v (qmul v t) :=
    (qmul_add v qone t).eqTrans (qadd_congr (qmul_one_right v vCan) (.eqRefl _))
  have eAt : Γ ⊢[PRAAx] evaluate E t ≐ shiftedDenominator t v :=
    (added_evaluation (leftPad Q one) (appendZero Q) _ t padLen addLen).eqTrans
      ((qadd_congr (pad_evaluation Q one t) (append_evaluation Q t)).eqTrans
        (dist.eqSymm.eqTrans (qmul_commutative _ _)))
  exact (evaluation_linearity E (evaluate Q qzero) t).eqTrans
    ((qmul_congr (.eqRefl _) eAt).eqTrans (qmul_commutative _ _))

private theorem reciprocal_product (x y B D : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (hx : Γ ⊢[PRAAx] lower x one B) (hy : Γ ⊢[PRAAx] lower y one D) :
    Γ ⊢[PRAAx] reciprocal (qmul x y) ≐ qmul (reciprocal x) (reciprocal y) := by
  let W := qmul (reciprocal x) (reciprocal y)
  let F := qmul x y
  let R := reciprocal F
  have iX := reciprocal_identity_of_lower x one B (le_refl one) hB hx
  have iY := reciprocal_identity_of_lower y one D (le_refl one) hD hy
  have prod : Γ ⊢[PRAAx] lower F one (B*D) :=
    lower_congr (.eqRefl _) (one_mul one) (.eqRefl _) (product_lower x y one B one D hB hD hx hy)
  have c := reciprocal_identity_of_lower F one (B*D) (le_refl one) (positive_product _ _ hB hD) prod
  have units : Γ ⊢[PRAAx] qmul F W ≐ qone :=
    (qmul_shuffle x y (reciprocal x) (reciprocal y)).eqTrans
      ((qmul_congr iX iY).eqTrans (qmul_one_right qone qone_canonical))
  exact (qmul_one_right R (reciprocal_canonical F)).eqSymm.eqTrans
    ((qmul_congr (.eqRefl R) units.eqSymm).eqTrans
      ((qmul_associative R F W).eqSymm.eqTrans
        ((qmul_congr ((qmul_commutative R F).eqTrans c) (.eqRefl W)).eqTrans
          ((qmul_commutative qone W).eqTrans (qmul_one_right W (qmul_canonical _ _))))))

/-- The literal polynomial quotient is the same canceled observation
used for the original chart, at every point with the two actual margins. -/
theorem quotient_at (P Q dP dQ t B D : PTm n)
    (hQ : Γ ⊢[PRAAx] length Q ≐ succ dQ)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (ht : Γ ⊢[PRAAx] lower (shiftedDenominator t (evaluate Q t)) one B)
    (h0 : Γ ⊢[PRAAx] lower (evaluate Q qzero) one D) :
    Γ ⊢[PRAAx] GaussianRationalQuotientPerturbation.quotient (evaluate (numerator P Q dP dQ) t)
        (evaluate (denominator Q dQ) t) ≐
      germ t (evaluate P qzero) (evaluate (differenceQuotient P dP) t) (evaluate Q t)
        (evaluate Q qzero) (evaluate (differenceQuotient Q dQ) t) := by
  let x := shiftedDenominator t (evaluate Q t)
  let y := evaluate Q qzero
  have inv : Γ ⊢[PRAAx] reciprocal (evaluate (denominator Q dQ) t) ≐ reciprocal (qmul x y) := by
    ipra_congr (reciprocal (var 0) : PTm 1) with [denominator_at Q dQ t hQ]
      using [GaussianRationalReciprocal.subst_reciprocal]
  exact qmul_congr (numerator_at P Q dP dQ t hQ) (inv.eqTrans (reciprocal_product x y B D hB hD ht h0))

/-- The cancellation preserves the denominator margin throughout the
explicit radius furnished by the original chart. -/
theorem denominator_floor_at_radius (Q dQ t M D : PTm n)
    (hQ : Γ ⊢[PRAAx] length Q ≐ succ dQ) (htc : Γ ⊢[PRAAx] canonical t)
    (hD : Γ ⊢[PRAAx] le one D) (ht : Γ ⊢[PRAAx] bounded t one (two*D*succ M))
    (hSlope : Γ ⊢[PRAAx] bounded (evaluate (differenceQuotient Q dQ) t) M one)
    (h0 : Γ ⊢[PRAAx] lower (evaluate Q qzero) one D) :
    Γ ⊢[PRAAx] lower (evaluate (denominator Q dQ) t) one (num 8*D*D) := by
  let y := evaluate Q qzero
  let q := evaluate Q t
  let x := shiftedDenominator t q
  let slope := evaluate (differenceQuotient Q dQ) t
  have inc : Γ ⊢[PRAAx] q ≐ qadd y (qmul t slope) :=
    (division_evaluation Q qzero t dQ hQ).eqTrans
      ((qadd_congr (qmul_congr (qsub_zero_right t htc) (.eqRefl _)) (.eqRefl _)).eqTrans (qadd_commutative _ _))
  have floor := shifted_denominator_lower t q y slope M D hD htc ht hSlope inc h0
  have factor := product_lower x y one (num 8*D) one D
    (positive_product _ _ (Common.one_le_succ _) hD) hD floor h0
  exact lower_congr (denominator_at Q dQ t hQ).eqSymm (one_mul one) (.eqRefl _) factor

/-- At physical zero the canceled denominator is Q(0) squared. -/
theorem denominator_floor_at_zero (Q dQ D : PTm n) (hQ : Γ ⊢[PRAAx] length Q ≐ succ dQ)
    (hD : Γ ⊢[PRAAx] le one D) (h0 : Γ ⊢[PRAAx] lower (evaluate Q qzero) one D) :
    Γ ⊢[PRAAx] lower (evaluate (denominator Q dQ) qzero) one (D*D) := by
  let y := evaluate Q qzero
  have yCan : Γ ⊢[PRAAx] canonical y := horner_canonical _ _ _
  have shifted : Γ ⊢[PRAAx] shiftedDenominator qzero y ≐ y :=
    (qmul_congr (qadd_zero_right qone qone_canonical) (.eqRefl _)).eqTrans
      ((qmul_commutative qone y).eqTrans (qmul_one_right y yCan))
  have e := (denominator_at (Γ := Γ) Q dQ qzero hQ).eqTrans (qmul_congr shifted (.eqRefl _))
  exact lower_congr e.eqSymm (one_mul one) (.eqRefl _) (product_lower y y one D one D hD hD h0 h0)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderGermPolynomial
