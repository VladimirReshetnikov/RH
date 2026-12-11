import IPRADerivations.Analysis.Exponential.Polynomials.GaussianAffineExponentialFold
import IPRADerivations.Analysis.Polynomials.Products.GaussianRationalPolynomialProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalMatrixFiniteSums
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! The rational polynomial for the actual finite Mellin error. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaMellinPolynomial

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianAffineExponentialFold (polynomialFold valueFold polynomial_fold_length polynomial_fold_evaluation)
open GaussianRationalCoefficientScaling (scaled scaled_length evaluation_linearity)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalMatrixFiniteSums (minusOne negative_as_minusOne)
open GaussianRationalMetric (qsub qnegative)
open GaussianRationalPolynomialBuffers (added added_length added_evaluation)
open GaussianRationalPolynomialProduct (product product_length product_evaluation)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def errorPolynomial (F M G K : PTm n) : PTm n :=
  added (product F M K K) (scaled (product G G K K) minusOne) (succ (K+K))

theorem error_length (F M G K : PTm n) : Γ ⊢[PRAAx] length (errorPolynomial F M G K) ≐ succ (K+K) :=
  added_length _ _ _

theorem error_evaluation (F M G K z : PTm n) (hF : Γ ⊢[PRAAx] length F ≐ succ K)
    (hM : Γ ⊢[PRAAx] length M ≐ succ K) (hG : Γ ⊢[PRAAx] length G ≐ succ K) :
    Γ ⊢[PRAAx] evaluate (errorPolynomial F M G K) z ≐
      qsub (qmul (evaluate F z) (evaluate M z)) (qmul (evaluate G z) (evaluate G z)) := by
  let S := product G G K K
  have shape := (scaled_length (Γ := Γ) S minusOne).eqTrans (product_length G G K K)
  have read := (evaluation_linearity S minusOne z).eqTrans
    ((qmul_congr (.eqRefl _) (product_evaluation G G K K z hG hG)).eqTrans (negative_as_minusOne _).eqSymm)
  have assembled := (added_evaluation (product F M K K) (scaled S minusOne) (succ (K+K)) z
    (product_length _ _ _ _) shape).eqTrans (qadd_congr (product_evaluation F M K K z hF hM) read)
  exact assembled.eqTrans (by ipra_gauss_eq)

/-- The three component tables must share the Taylor degree. Their
individual meshes and stored time rows remain independent. -/
def mellinPolynomial (f m g : PTm 2) (K Nf Nm Ng xf xm xg : PTm n) : PTm n :=
  errorPolynomial (polynomialFold f K Nf xf) (polynomialFold m K Nm xm) (polynomialFold g K Ng xg) K

theorem mellin_length (f m g : PTm 2) (K Nf Nm Ng xf xm xg : PTm n) :
    Γ ⊢[PRAAx] length (mellinPolynomial f m g K Nf Nm Ng xf xm xg) ≐ succ (K+K) :=
  error_length _ _ _ _

/-- Read the original finite completed product, mollifier, and Gamma
square from the same stored polynomial at any rational rectangle node. -/
theorem mellin_evaluation (f m g : PTm 2) (K Nf Nm Ng xf xm xg z : PTm n) :
    Γ ⊢[PRAAx] evaluate (mellinPolynomial f m g K Nf Nm Ng xf xm xg) z ≐
      qsub (qmul (valueFold f K Nf xf z) (valueFold m K Nm xm z))
        (qmul (valueFold g K Ng xg z) (valueFold g K Ng xg z)) := by
  have fs := polynomial_fold_length (Γ := Γ) f K Nf xf
  have ms := polynomial_fold_length (Γ := Γ) m K Nm xm
  have gs := polynomial_fold_length (Γ := Γ) g K Ng xg
  have first := error_evaluation _ _ _ K z fs ms gs
  have fRead := polynomial_fold_evaluation (Γ := Γ) f K Nf xf z
  have mRead := polynomial_fold_evaluation (Γ := Γ) m K Nm xm z
  have gRead := polynomial_fold_evaluation (Γ := Γ) g K Ng xg z
  exact first.eqTrans (GaussianRationalSyntheticDivision.qsub_congr (qmul_congr fRead mRead) (qmul_congr gRead gRead))

#print axioms mellin_evaluation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaMellinPolynomial
