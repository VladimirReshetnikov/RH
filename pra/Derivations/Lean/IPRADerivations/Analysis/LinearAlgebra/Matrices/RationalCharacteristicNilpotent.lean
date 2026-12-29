import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCayleyHamilton
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicCommutation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixScalingLaws
import IPRADerivations.Analysis.Polynomials.Horner.GaussianRationalPowerMinusOne
import IPRADerivations.Analysis.Polynomials.Interpolation.GaussianRationalGridCoefficientEquality

/-! # Nilpotence detected by the characteristic polynomial on a grid

The finite grid identifies the coefficients of X^m. After the leading
one each Horner step multiplies the partial value by A. The last
partial value is zero by Cayley–Hamilton. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.Analysis.RationalCharacteristicVariation

open_ipra
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalCharacteristicPolynomial (polynomial subst_polynomial polynomial_length polynomial_canonical)
open GaussianRationalGridCoefficientEquality (gridEqual subst_gridEqual coefficient_recode_equal
  bounded_coefficient_range)
open GaussianRationalPowerMinusOne (monomial subst_monomial monomial_length coefficient_at)
open GaussianRationalSyntheticDivision (canonical_coefficient_at qzero_canonical)
open GaussianTranslatedNonconstant (recode_eq recode_congr)
open RationalArgmin (subst_rationalEq)
open RationalBlockTriangular (zeroMat subst_zeroMat zeroMat_at subst_matAdd matAdd_congr_matEq
  matAdd_zero_left matAdd_zero_right matMul_zero_left)
open RationalCyclicAction (power subst_power power_zero power_succ commute_power)
open RationalDivision (rationalEq_of_eq)
open RationalGaussianEmbedding (scalarOne scalarZero subst_scalarZero)
open RationalGaussianRealPart (real_zero)
open RationalMatrixAlgebra
open RationalMatrixHorner (scalarHorner_zero scalarHorner_succ)
open RationalMatrixScaling (scalarMat subst_scalarMat constVec constVec_at scaleMat_eq_mul_left scaleMat_one)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A i m : PTm n}

theorem coeff_succ_of_monomial
    (h : Γ ⊢[PRAAx] gridEqual (polynomial (matrix A m m) m) (monomial m) m)
    (hi : Γ ⊢[PRAAx] le (succ i) m) :
    Γ ⊢[PRAAx] coeff A m (succ i) ≐ scalarZero := by
  have len := polynomial_length (Γ := Γ) (matrix A m m) m
  have ok := canonical_coefficient_at _ _ (polynomial_canonical _ _)
    (bounded_coefficient_range _ _ _ len hi)
  have tail := (coefficient_at m (succ i) (Order.lt_succ_of_le hi)).eqTrans
    (RationalArithmetic.select_one _ _ _ (Signum.sg_succ i))
  have e := ipra_chain [← recode_eq _ ok,
    coefficient_recode_equal _ _ _ _ len (monomial_length m) h hi,
    recode_congr tail,recode_eq _ qzero_canonical]
  exact (congrFst e).eqTrans real_zero

private theorem scalar_zero (m : PTm n) :
    Γ ⊢[PRAAx] matEq (scalarMat scalarZero m) (zeroMat m m) m m := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] using [subst_rationalEq,subst_cell,subst_scalarMat,subst_scalarZero,subst_zeroMat]
  ipra_scope [i,j] sh Δ shifting [m]
  refine rationalEq_of_eq (Prf.eqTrans ?_ (zeroMat_at _ _ _ _ hi hj).eqSymm)
  unfold scalarMat
  ipra_cases (eq_or_ne i j) as [e,ne] with [hi,hj]
  · exact (diagMat_diag m' (constVec scalarZero m') i j hi hj e).eqTrans (constVec_at _ _ _ hi)
  · exact diagMat_off m' (constVec scalarZero m') i j hi hj ne

private theorem scalar_one (m : PTm n) :
    Γ ⊢[PRAAx] matEq (scalarMat scalarOne m) (identityMat m) m m :=
  ipra_chain matEq_trans [matEq_symm (matMul_id_right _ _ _),
    matEq_symm (scaleMat_eq_mul_left scalarOne (identityMat m) m m),scaleMat_one _ _ _]

theorem partial_monomial
    (h : Γ ⊢[PRAAx] gridEqual (polynomial (matrix A m m) m) (monomial m) m)
    (hi : Γ ⊢[PRAAx] le i m) :
    Γ ⊢[PRAAx] matEq (partialValue A m (succ i)) (power A m i) m m := by
  ipra_binduct_upto i using [subst_partialValue,subst_power,subst_matEq]
  · unfold partialValue
    ipra_rw [scalarHorner_succ coefficients A m (pairT A m) (zero_le m),
      coefficients_monic A m,power_zero] using [subst_matEq,subst_matAdd,subst_scalarMat]
    exact matEq_trans (matAdd_congr_matEq (scalar_one m)
      (matEq_trans (matMul_congr_left A m m m (scalarHorner_zero coefficients A m m (pairT A m)))
        (matMul_zero_left _ _ _ _))) (matAdd_zero_right _ _ _)
  ipra_step [ih,hj] with [h,hi] using [subst_matEq,subst_power,subst_partialValue,
    subst_gridEqual,subst_polynomial,subst_matrix,subst_monomial]
  ipra_scope j sh Δ shifting [A,m]
  have bound := le_trans hj hi
  unfold partialValue
  ipra_rw [scalarHorner_succ coefficients A' m' (pairT A' m') bound,
    coefficients_at A' m' (succ j),coeff_succ_of_monomial h bound,power_succ] using
      [subst_matEq,subst_matAdd,subst_scalarMat]
  exact ipra_chain matEq_trans [matAdd_congr_matEq (scalar_zero m')
    (matMul_congr_left A' m' m' m' ih),matAdd_zero_left _ _ _,
    matEq_symm (commute_power _ (matEq_refl _ _ _))]

theorem nilpotent_of_monomial
    (h : Γ ⊢[PRAAx] gridEqual (polynomial (matrix A m m) m) (monomial m) m) :
    Γ ⊢[PRAAx] matEq (power A m m) (zeroMat m m) m m :=
  matEq_trans (matEq_symm (partial_monomial h (le_refl m))) (cayley_hamilton A m)

#print axioms coeff_succ_of_monomial
#print axioms partial_monomial
#print axioms nilpotent_of_monomial

end LeanProofs.IPRA.Analysis.RationalCharacteristicVariation
