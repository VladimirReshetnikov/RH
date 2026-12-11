import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripNormalizationSchedule
import IPRADerivations.Analysis.Exponential.Polynomials.GaussianRationalPolynomialExponential
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.DyadicLogBound

/-! # Finite polynomial for the damped theta strip

The input polynomial is written in the centered variable `z = s - 1/2`.
The same fixed harmonic observation of `log 2` supplies the linear
coefficient at every rectangle node.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripDampedPolynomial

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open TwistThetaStripNormalizationSchedule (slopeIndex dampingDenominator)
open GaussianEuclideanDistanceName (fraction)
open RationalGaussianEmbedding (embed embed_canonical)
open GaussianRationalHorner (evaluate qmul qadd)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr)
open GaussianRationalMonicReduction (singleton singleton_length singleton_evaluation)
open GaussianRationalPolynomialBuffers
  (added added_length added_evaluation appendZero append_length append_evaluation leftPad pad_length pad_evaluation)
open GaussianRationalPolynomialExponential (polynomial polynomial_length polynomial_evaluation scalarSum)
open GaussianRationalPolynomialProduct (product product_length product_evaluation)
open GaussianRationalCoefficientScaling (scaled scaled_length evaluation_linearity)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def slope (S k p : PTm n) : PTm n :=
  embed (RationalArithmetic.multiply (fraction (two*slopeIndex S k) (num 3))
    (CountedDiskDyadicLog.logTwo p))

def damping (h : PTm n) : PTm n := embed (fraction one (dampingDenominator h))

def prefactor (S : PTm n) : PTm n := embed (fraction one (pw S (num 4)))

def exponent (S k h p z : PTm n) : PTm n :=
  qadd (qmul (qmul (damping h) z) z) (qmul (slope S k p) z)

/-- Coefficients of the quadratic exponent, stored in Horner order. -/
def exponentPolynomial (S k h p : PTm n) : PTm n :=
  added (appendZero (appendZero (singleton (damping h))))
    (leftPad (appendZero (singleton (slope S k p))) one) (succ two)

/-- Multiplication by the finite exponential and its constant prefactor. -/
def damped (P N S k h p K : PTm n) : PTm n :=
  scaled (product (polynomial (exponentPolynomial S k h p) two K) P (K*two) N) (prefactor S)

theorem exponent_length (S k h p : PTm n) :
    Γ ⊢[PRAAx] length (exponentPolynomial S k h p) ≐ succ two :=
  added_length _ _ _

theorem exponent_evaluation (S k h p z : PTm n) :
    Γ ⊢[PRAAx] evaluate (exponentPolynomial S k h p) z ≐ exponent S k h p z := by
  let A := singleton (damping h)
  let B := singleton (slope S k p)
  have hA : Γ ⊢[PRAAx] length (appendZero (appendZero A)) ≐ succ two :=
    (append_length _).eqTrans (congrSucc ((append_length A).eqTrans (congrSucc (singleton_length _))))
  have hB : Γ ⊢[PRAAx] length (leftPad (appendZero B) one) ≐ succ two :=
    (pad_length _ _).eqTrans
      ((congrAdd (.eqRefl _) ((append_length B).eqTrans (congrSucc (singleton_length _)))).eqTrans (by ipra_ring))
  have readA : Γ ⊢[PRAAx] evaluate A z ≐ damping h :=
    (singleton_evaluation _ z).eqTrans (GaussianTranslatedNonconstant.recode_eq _ (embed_canonical _))
  have readB : Γ ⊢[PRAAx] evaluate B z ≐ slope S k p :=
    (singleton_evaluation _ z).eqTrans (GaussianTranslatedNonconstant.recode_eq _ (embed_canonical _))
  exact (added_evaluation _ _ _ z hA hB).eqTrans
    (qadd_congr ((append_evaluation _ z).eqTrans
      (qmul_congr ((append_evaluation A z).eqTrans (qmul_congr readA (.eqRefl _))) (.eqRefl _)))
      ((pad_evaluation _ _ z).eqTrans ((append_evaluation B z).eqTrans (qmul_congr readB (.eqRefl _)))))

theorem damped_length (P N S k h p K : PTm n) :
    Γ ⊢[PRAAx] length (damped P N S k h p K) ≐ succ (K*two+N) :=
  (scaled_length _ _).eqTrans (product_length _ _ _ _)

theorem damped_evaluation (P N S k h p K z : PTm n)
    (hP : Γ ⊢[PRAAx] length P ≐ succ N) :
    Γ ⊢[PRAAx] evaluate (damped P N S k h p K) z ≐
      qmul (prefactor S) (qmul (scalarSum (exponent S k h p z) K) (evaluate P z)) := by
  let C := exponentPolynomial S k h p
  have readExp : Γ ⊢[PRAAx] evaluate (polynomial C two K) z ≐ scalarSum (exponent S k h p z) K :=
    (polynomial_evaluation C two K z (exponent_length S k h p)).eqTrans
      (by ipra_congr (scalarSum (var 0) (var 1) : PTm 2) with
        [exponent_evaluation S k h p z, Prf.eqRefl K])
  exact (evaluation_linearity _ _ z).eqTrans
    (qmul_congr (.eqRefl _) ((product_evaluation _ _ _ _ z (polynomial_length C two K) hP).eqTrans
      (qmul_congr readExp (.eqRefl _))))

#print axioms exponent_evaluation
#print axioms damped_evaluation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripDampedPolynomial
