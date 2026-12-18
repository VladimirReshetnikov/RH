import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianCharacteristicTraces
import IPRADerivations.Analysis.Polynomials.Products.Convolution.GaussianPolynomialPrefixZero
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantMultiplication
import IPRADerivations.Analysis.LinearAlgebra.Determinants.SpecialMatrices.GaussianScalarDiagonalDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianDeterminantSignTransport

/-! # Transfer of determinants by the first m traces

The constant coefficient gives det(−A). Multiplying by the determinant
of the common diagonal matrix −I restores the original determinant. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.GaussianCharacteristicVariation

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalCharacteristicPolynomial (polynomial polynomial_evaluation polynomial_length
  shiftedTable shifted_lookup subst_shiftedTable)
open GaussianRationalHorner (qzero subst_qzero qmul)
open GaussianRationalMatrixFiniteSums (matrixProduct subst_matrixProduct minusOne
  subst_minusOne negative_as_minusOne)
open GaussianRationalMetric (qnegative_canonical)
open GaussianRationalSyntheticDivision (qzero_add qmul_zero_left qadd_congr qmul_congr)
open GaussianRationalValueEquality (equal_values_of_recode_equal)
open GaussianScalarDeterminant (scalarDet scalarCellsEqual scalarRowEqual scalar_det_congr)
open GaussianScalarDeterminantMultiplication (scalar_det_multiply)
open GaussianScalarDiagonalDeterminant (diagonal subst_diagonal diagonal_left_action weight_upper)
open GaussianTranslatedNonconstant (recode recode_eq recode_congr recode_canonical)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B m : PTm n}

private theorem unshift (A m : PTm n) :
    Γ ⊢[PRAAx] scalarCellsEqual
      (matrixProduct (diagonal minusOne m m) (shiftedTable A m qzero) m) A m := by
  unfold scalarCellsEqual
  ipra_enter [hi] using [subst_matrixProduct,subst_diagonal,subst_minusOne,subst_shiftedTable,subst_qzero]
  unfold scalarRowEqual
  ipra_enter [hj] with [hi] using [subst_matrixProduct,subst_diagonal,subst_minusOne,subst_shiftedTable,subst_qzero]
  have d := (shifted_lookup (Syn.shift (Syn.shift A)) _ qzero _ _ hi hj).eqTrans
    ((qadd_congr (qmul_zero_left _) (.eqRefl _)).eqTrans (qzero_add _ (qnegative_canonical _)))
  have e := (diagonal_left_action minusOne _ _ _ _ _ hi hj).eqTrans
    ((qmul_congr (weight_upper _ _ _ hi) d).eqTrans
      ((negative_as_minusOne _).eqSymm.eqTrans (GaussianDeterminantSignTransport.negative_involution_recode _)))
  exact equal_values_of_recode_equal _ _ ((recode_congr e).eqTrans (recode_eq _ (recode_canonical _)))

theorem determinant_constant (A m : PTm n) :
    Γ ⊢[PRAAx] scalarDet A m ≐ qmul (scalarDet (diagonal minusOne m m) m)
      (recode (entry (polynomial A m) m)) :=
  (scalar_det_congr _ _ _ (unshift A m)).eqSymm.eqTrans ((scalar_det_multiply _ _ _).eqTrans
    (qmul_congr (.eqRefl _) ((polynomial_evaluation A m qzero).eqSymm.eqTrans
      (GaussianPolynomialLowPrefix.evaluate_zero _ _ (polynomial_length A m)))))

theorem determinant_of_traces (h : Γ ⊢[PRAAx] sameTraces A B m) :
    Γ ⊢[PRAAx] scalarDet A m ≐ scalarDet B m :=
  (determinant_constant A m).eqTrans
    ((qmul_congr (.eqRefl _) (recode_congr (coefficient_of_traces h (le_refl m)))).eqTrans
      (determinant_constant B m).eqSymm)

#print axioms determinant_constant
#print axioms determinant_of_traces

end LeanProofs.IPRA.Analysis.GaussianCharacteristicVariation
