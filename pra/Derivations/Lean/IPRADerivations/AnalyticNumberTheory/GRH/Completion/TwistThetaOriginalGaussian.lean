import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussianSchedule
import IPRADerivations.Analysis.Trigonometry.Pi.GaussianPiRationalScale
import IPRADerivations.Analysis.Names.Arithmetic.GaussianBoundedInverseApartness

/-! Evaluate the reciprocal of the original named positive Gaussian
exponential, using pi itself as a name. The exact finite readback uses
the pi sample selected by the nested observation clocks. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOriginalGaussian

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianDominantPairAlgebra (radiusPoint radius_multiply radius_congr)
open GaussianRationalReciprocal (power reciprocal reciprocal_canonical)
open GaussianRationalFiniteSum (sum_index_congr)
open GaussianRationalPolynomialExponential (scalarSum scalarBody)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianNameArithmetic (recode_congr)
open GaussianNameEquivalence (crossEquivalent cross_trans)
open GaussianNameRingLaws (negativeF negativeData oneF)
open GaussianPositiveExponentialTermBound (original_monomial_lower)
open GaussianPositiveRationalExponentialDecay (inverseQuery degree_in_cutoff)
open TwistThetaGaussianSchedule (piNumerator piDenominator pi_guard pi_sample_at)
open TwistThetaGaussianReadback (literalWeight)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev piF := GaussianGammaHalfPiName.nameF
private abbrev argumentF := GaussianPiRationalScale.nameF
private abbrev positiveF := GaussianRadiusExponentialName.nameF argumentF

def argumentData (A B x : PTm n) : PTm n :=
  GaussianPiRationalScale.data false (A*A) (B*B) (A*A) x

def argumentRadius (A x : PTm n) : PTm n := (A*A)*GaussianNameBounds.U piF x+two

def argumentPiClock (A p : PTm n) : PTm n := GaussianBoundedConstantProductName.clock p (A*A)

def positiveData (A B x : PTm n) : PTm n :=
  GaussianRadiusExponentialName.data (argumentRadius A x) (argumentData A B x)

abbrev weightF : PR 2 := GaussianNameReciprocal.nameF positiveF

def weightData (A B x : PTm n) : PTm n := GaussianNameReciprocal.nameData zero (positiveData A B x)

ipra_subst argumentData
ipra_subst argumentRadius
ipra_subst positiveData
ipra_subst weightData

def piClock (A x p : PTm n) : PTm n :=
  argumentPiClock A (GaussianRadiusExponentialName.inputPrecision (argumentRadius A x) (inverseQuery p))

def weightCutoff (A x p : PTm n) : PTm n :=
  GaussianRadiusExponentialName.index (argumentRadius A x) (inverseQuery p)

theorem weight_cutoff_guard (A x p : PTm n) : Γ ⊢[PRAAx] le two (weightCutoff A x p) :=
  degree_in_cutoff ((A*A)*GaussianNameBounds.U piF x) two (inverseQuery p)

private theorem argument_input (A B x : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] GaussianRadiusExponentialName.input argumentF (argumentRadius A x) (argumentData A B x) := by
  have hBB := Common.one_le_mul B B hB hB
  have room := le_congr (Common.mul_one_right (A*A)) (.eqRefl _) (mul_le_mul_left (A*A) hBB)
  exact GaussianExponentialRadiusIndependence.input_widen _ _ _ _
    (GaussianPiRationalScale.exponential_input false (A*A) (B*B) (A*A) x hBB room) (le_add_right _ _)

private theorem argument_at (A B x p : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    let t := argumentPiClock A p
    Γ ⊢[PRAAx] ap2 argumentF p (argumentData A B x) ≐
      radiusPoint (piNumerator t*(A*A)) (piDenominator t*(B*B)) := by
  intro t
  have hBB := Common.one_le_mul B B hB hB
  have hPi := (pi_guard (Γ := Γ) t).andE₁
  refine (GaussianBoundedConstantProductName.sample_at piF p (A*A) (radiusPoint (A*A) (B*B)) x).eqTrans ?_
  exact (qmul_congr (.eqRefl _) (pi_sample_at t x)).eqTrans
    ((radius_multiply (A*A) (B*B) (piNumerator t) (piDenominator t) hBB hPi).eqTrans
      (radius_congr (mul_comm _ _) (mul_comm _ _)))

private theorem positive_at (A B x p : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    let t := argumentPiClock A (GaussianRadiusExponentialName.inputPrecision (argumentRadius A x) p)
    Γ ⊢[PRAAx] ap2 positiveF p (positiveData A B x) ≐
      scalarSum (radiusPoint (piNumerator t*(A*A)) (piDenominator t*(B*B)))
        (GaussianRadiusExponentialName.index (argumentRadius A x) p) := by
  intro t
  exact (GaussianRadiusExponentialName.sample_at argumentF (argumentRadius A x) p (argumentData A B x)).eqTrans
    (sum_index_congr scalarBody (.eqRefl _)
      (argument_at A B x (GaussianRadiusExponentialName.inputPrecision (argumentRadius A x) p) hB))

private theorem positive_apart (A B x : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] GaussianNameReciprocal.apart positiveF zero (positiveData A B x) := by
  let p := GaussianNameReciprocal.anchor (zero : PTm n)
  let t := argumentPiClock A (GaussianRadiusExponentialName.inputPrecision (argumentRadius A x) p)
  let a := piNumerator t*(A*A)
  let b := piDenominator t*(B*B)
  let K := GaussianRadiusExponentialName.index (argumentRadius A x) p
  have hb := Common.one_le_mul (piDenominator t) (B*B) (pi_guard (Γ := Γ) t).andE₁ (Common.one_le_mul B B hB hB)
  have first := original_monomial_lower a b zero K hb (zero_le K)
  have den : Γ ⊢[PRAAx] Products.fact (zero : PTm n)*pw b zero ≐ one := (congrMul (fact_zero zero) (pw_zero b)).eqTrans (one_mul one)
  have low : Γ ⊢[PRAAx] lower (ap2 positiveF p (positiveData A B x)) one one :=
    lower_congr (positive_at A B x p hB).eqSymm (pw_zero a) den first
  exact GaussianNameReciprocal.lower_congr (.eqRefl _) (pw_zero two).eqSymm low

/-- The actual reciprocal name is the negative Gaussian exponential on
the same named pi input. -/
theorem negative_equivalence (A B x : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] crossEquivalent weightF (GaussianRadiusExponentialName.nameF (negativeF argumentF))
      (weightData A B x)
      (GaussianRadiusExponentialName.data (argumentRadius A x) (negativeData (argumentData A B x))) := by
  let R := argumentRadius A x
  let y := argumentData A B x
  let pf := positiveData A B x
  let nf := GaussianRadiusExponentialName.nameF (negativeF argumentF)
  let ny := GaussianRadiusExponentialName.data R (negativeData y)
  have h := argument_input A B x hB
  have prod := GaussianExponentialInverse.exponential_inverse argumentF R y h
  have aligned := cross_trans _ oneF oneF _ y pf prod (GaussianBoundedInverseApartness.ones_equivalent y pf)
  exact GaussianBoundedInverseApartness.reciprocal_matches_inverse positiveF nf zero pf ny
    (GaussianRadiusExponentialName.name_regular argumentF R y h)
    (GaussianRadiusExponentialName.name_regular (negativeF argumentF) R (negativeData y)
      (GaussianExponentialInverse.negative_input argumentF R y h))
    (positive_apart A B x hB) aligned

/-- The actual Gaussian monomial sample is exactly the finite Taylor
quotient used in the theta pair bound. Both the pi precision and the
Taylor cutoff come from the original name's observation clock. -/
theorem weight_at (A B j x p : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    let t := piClock A x p
    Γ ⊢[PRAAx] qmul (power (radiusPoint A B) j) (ap2 weightF p (weightData A B x)) ≐
      literalWeight A B (piNumerator t) (piDenominator t) j (weightCutoff A x p) := by
  intro t
  let q := scalarSum (radiusPoint (piNumerator t*(A*A)) (piDenominator t*(B*B))) (weightCutoff A x p)
  have exactExp := positive_at A B x (inverseQuery p) hB
  have raw := GaussianNameReciprocal.name_at (Γ := Γ) positiveF zero (positiveData A B x) p
  have result : Γ ⊢[PRAAx] ap2 weightF p (weightData A B x) ≐ reciprocal q :=
    raw.eqTrans ((recode_congr (GaussianNameReciprocal.reciprocal_congr exactExp)).eqTrans
      (GaussianNamedSmallPerturbationTransport.recode_fixed _ (reciprocal_canonical q)))
  exact qmul_congr (.eqRefl _) result

#print axioms negative_equivalence
#print axioms weight_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOriginalGaussian
