import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianCharacteristicCoefficients
import IPRADerivations.Analysis.Polynomials.Coefficients.Operations.GaussianRationalCoefficientRecursion

/-! # Newton's identity in terms of a column variation

The i-th coefficient of the variation in the direction A is −i times the
i-th descending coefficient of det(zI−A). Positive-scale cancellation lets
us recover that coefficient from the variation. -/

set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.GaussianCharacteristicVariation

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalCharacteristicPolynomial (polynomial polynomial_length polynomial_canonical)
open GaussianRationalCoefficientRecursion (scale_cancel)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalGridCoefficientEquality (bounded_coefficient_range)
open GaussianRationalHorner (qzero qmul qadd qadd_canonical)
open GaussianRationalMatrixFiniteSums (matrixProduct)
open GaussianRationalMatrixTrace (trace)
open GaussianRationalNaturalScale (natScale natScale_as_product natScale_add natScale_congr
  natScale_canonical naturalPoint subst_naturalPoint natural_point_add natural_point_zero natural_point_one)
open GaussianRationalSumAlgebra (qadd_associative)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qsub_congr qzero_canonical
  qadd_sub_cancel qzero_add canonical_coefficient_at)
open GaussianReciprocalHorner (qsub_add_cancel)
open GaussianScalarIdentityDeterminant (identityTable subst_identityTable identity_lookup)
open GaussianScalarTriangularDeterminant (diagonalBody diagonal_body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {j m : PTm n}

private theorem diagonal_sum (hj : Γ ⊢[PRAAx] le j m) :
    Γ ⊢[PRAAx] sum diagonalBody j (identityTable m) ≐ naturalPoint j := by
  ipra_induct_upto j (trivial) using [subst_sum,subst_identityTable,subst_naturalPoint]
  · exact (GaussianRationalFiniteSum.sum_zero _ _).eqTrans natural_point_zero.eqSymm
  · ipra_step [ih,hi] with [hj] using [subst_sum,subst_identityTable,subst_naturalPoint]
    ipra_scope i sh Δ
    have h := le_trans hi hj
    refine (GaussianRationalFiniteSum.sum_succ _ _ _).eqTrans ?_
    rw [diagonal_body_at]
    have d := (identity_lookup _ _ _ h h).eqTrans (RationalArithmetic.select_one _ _ _
      (eqb_of_eq (.eqRefl _)))
    refine (qadd_congr ih (d.eqTrans natural_point_one.eqSymm)).eqTrans
      ((natural_point_add i one).eqTrans ?_)
    ipra_congr (naturalPoint (var 0) : PTm 1) with [(succ_eq_add_one i).eqSymm]

theorem trace_identity (m : PTm n) :
    Γ ⊢[PRAAx] trace (identityTable m) m ≐ naturalPoint m :=
  diagonal_sum (le_refl _)

private theorem split_product (a : PTm n) (hj : Γ ⊢[PRAAx] le j m) :
    Γ ⊢[PRAAx] qmul (trace (identityTable m) m) a ≐
      qadd (natScale j a) (natScale (monus m j) a) :=
  (qmul_congr (trace_identity m) (.eqRefl a)).eqTrans ((natScale_as_product m a).eqSymm.eqTrans
    ((natScale_congr (eq_add_of_le hj) (.eqRefl _)).eqTrans (natScale_add _ _ _)))

theorem newton (A : PTm n) (hj : Γ ⊢[PRAAx] le j m) :
    Γ ⊢[PRAAx] qadd (entry (buffer A (matrixProduct A (identityTable m) m) m) j)
      (natScale j (entry (polynomial A m) j)) ≐ qzero := by
  let a := entry (polynomial A m) j
  let b := natScale (monus m j) a
  have h := (euler_step A hj).eqTrans ((qadd_congr (.eqRefl _) (split_product a hj)).eqTrans
    (qadd_associative _ _ _).eqSymm)
  exact (qsub_add_cancel _ b (qadd_canonical _ _)).eqSymm.eqTrans
    ((qsub_congr (h.eqSymm.eqTrans (qzero_add b (natScale_canonical _ _)).eqSymm) (.eqRefl b)).eqTrans
      (qsub_add_cancel _ _ qzero_canonical))

theorem recover {A B : PTm n} (hj : Γ ⊢[PRAAx] le j m) (hp : Γ ⊢[PRAAx] le one j)
    (e : Γ ⊢[PRAAx] entry (buffer A (matrixProduct A (identityTable m) m) m) j ≐
      entry (buffer B (matrixProduct B (identityTable m) m) m) j) :
    Γ ⊢[PRAAx] entry (polynomial A m) j ≐ entry (polynomial B m) j := by
  refine scale_cancel j _ _ hp
    (canonical_coefficient_at _ _ (polynomial_canonical _ _) (bounded_coefficient_range _ _ _
      (polynomial_length _ _) hj))
    (canonical_coefficient_at _ _ (polynomial_canonical _ _) (bounded_coefficient_range _ _ _
      (polynomial_length _ _) hj)) ?_
  exact (qadd_sub_cancel _ _ (natScale_canonical _ _)).eqSymm.eqTrans
    ((qsub_congr ((newton A hj).eqTrans (newton B hj).eqSymm) e).eqTrans
      (qadd_sub_cancel _ _ (natScale_canonical _ _)))

#print axioms trace_identity
#print axioms newton
#print axioms recover

end LeanProofs.IPRA.Analysis.GaussianCharacteristicVariation
