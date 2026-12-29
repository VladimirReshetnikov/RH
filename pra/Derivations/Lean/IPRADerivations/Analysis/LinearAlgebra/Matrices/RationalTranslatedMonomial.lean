import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCharacteristicTranslate
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicQuadraticDomain
import IPRADerivations.Analysis.Polynomials.Elimination.Bivariate.Rational.RationalBivariateGridCoefficients
import IPRADerivations.Analysis.Polynomials.Interpolation.GaussianRationalGridCoefficientEquality
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.MonicReduction.GaussianIntegralGridRemainder
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedDistance

/-! # A linear factor on the translated interpolation grid

The monic polynomial with coefficients [1,a] takes the value i at
i − a. Translating the matrix by aI therefore converts a linear power
test into agreement with X^m on the ordinary grid. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.RationalCharacteristicVariation

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianIntegralGridRemainder (monomial_evaluation)
open GaussianRationalCharacteristicPolynomial (polynomial subst_polynomial)
open GaussianRationalFiniteGridIdentity (gridPoint subst_gridPoint point_canonical)
open GaussianRationalGridCoefficientEquality (gridEqual)
open GaussianRationalHorner (evaluate subst_evaluate qadd)
open GaussianRationalLinearProduct (add_sub_right)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalPowerMinusOne (monomial subst_monomial)
open GaussianRationalReciprocal (power subst_power)
open GaussianRationalSyntheticDivision (qone qone_canonical qadd_congr qsub_congr)
open GaussianReciprocalHorner (qmul_one_right qadd_commutative)
open RationalArithmetic (recode)
open RationalBivariateGridCoefficients (grid_point_embedding)
open RationalDivision (subtract)
open RationalGaussianEmbedding (scalarOne embed subst_embed embed_canonical embed_congr
  embed_one embed_recode embed_subtract)
open RationalMonicDomain (two_terms)
open RationalPolynomialGaussianEmbedding (evaluation_conjugacy coefficients_length coefficient_lookup)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A a m i C : PTm n}

def linearPowerOnGrid (A a m : PTm n) :=
  Fm.all (le (var 0) (Syn.shift m) ⟶
    evaluate (polynomial (matrix (Syn.shift A) (Syn.shift m) (Syn.shift m)) (Syn.shift m))
      (qsub (gridPoint (var 0)) (embed (Syn.shift a))) ≐ power (gridPoint (var 0)) (Syn.shift m))

ipra_subst linearPowerOnGrid [subst_evaluate,subst_polynomial,subst_matrix,subst_qsub,
  subst_gridPoint,subst_embed,subst_power,Syn.subst_shift,Syn.shift_subst]

theorem linearPowerOnGrid_at (eval : Γ ⊢[PRAAx] linearPowerOnGrid A a m)
    (hi : Γ ⊢[PRAAx] le i m) :
    Γ ⊢[PRAAx] evaluate (polynomial (matrix A m m) m) (qsub (gridPoint i) (embed a)) ≐
      power (gridPoint i) m := by
  ipra_elim eval at i with [hi] using [linearPowerOnGrid,subst_evaluate,subst_polynomial,
    subst_matrix,subst_qsub,subst_gridPoint,subst_embed,subst_power]

theorem translated_monomial (eval : Γ ⊢[PRAAx] linearPowerOnGrid A a m) :
    Γ ⊢[PRAAx] gridEqual (polynomial (matrix (translate A a m) m m) m) (monomial m) m := by
  unfold gridEqual
  ipra_enter [hi] with [eval] using [subst_linearPowerOnGrid,subst_evaluate,subst_polynomial,
    subst_matrix,subst_translate,subst_gridPoint,subst_monomial]
  exact ipra_chain [translate_evaluation _ _ _ _,linearPowerOnGrid_at eval hi,← monomial_evaluation _ _]

theorem linear_embedded_value (z : PTm n) (len : Γ ⊢[PRAAx] length C ≐ two)
    (head : Γ ⊢[PRAAx] entry C zero ≐ scalarOne) :
    Γ ⊢[PRAAx] embed (RationalPolynomialGaussianEmbedding.evaluate C z) ≐
      qadd (embed z) (embed (entry C one)) := by
  have h₀ := coefficient_lookup C (length C) zero
    (lt_congr (.eqRefl _) len.eqSymm (zero_lt_succ one))
  have h₁ := coefficient_lookup C (length C) one
    (lt_congr (.eqRefl _) len.eqSymm (le_refl two))
  exact ipra_chain [evaluation_conjugacy C z,
    two_terms _ _ qone _ ((coefficients_length C (length C)).eqTrans len)
      (h₀.eqTrans ((embed_congr head).eqTrans embed_one)) h₁ qone_canonical,
    qadd_congr ((qmul_commutative _ _).eqTrans (qmul_one_right _ (embed_canonical z))) (.eqRefl _)]

theorem linear_grid_value (i : PTm n) (len : Γ ⊢[PRAAx] length C ≐ two)
    (head : Γ ⊢[PRAAx] entry C zero ≐ scalarOne) :
    Γ ⊢[PRAAx] embed (RationalPolynomialGaussianEmbedding.evaluate C
      (subtract (RationalBivariateGridCoefficients.gridPoint i) (recode (entry C one)))) ≐
      gridPoint i :=
  ipra_chain [linear_embedded_value _ len head,
    qadd_congr ((embed_subtract _ _).eqTrans
      (qsub_congr (grid_point_embedding i) (embed_recode _))) (.eqRefl _),
    qadd_commutative _ _,add_sub_right _ _ (point_canonical i)]

#print axioms linearPowerOnGrid_at
#print axioms translated_monomial
#print axioms linear_embedded_value
#print axioms linear_grid_value

end LeanProofs.IPRA.Analysis.RationalCharacteristicVariation
