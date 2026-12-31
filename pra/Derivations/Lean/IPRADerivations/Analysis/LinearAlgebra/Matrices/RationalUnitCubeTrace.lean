import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSpectralAndTraceBounds
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumConstants
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalAbsoluteTriangle

/-! # Trace bound for rational quadratic forms on the unit cube

A column with coordinates in [−1, 1] has squared Euclidean length at
most its dimension. Pairing with a symmetric positive semidefinite
matrix H therefore costs at most the dimension times the trace of H. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Analysis.RationalSpectralAndTraceBounds

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalL1 (scalarAbs subst_scalarAbs le_abs)
open GaussianRationalRowIndependence (transpose transpose_lookup subst_transpose)
open GaussianRationalRowSpan (columnData subst_columnData)
open GaussianRationalSyntheticBounds (natCode)
open RationalAbsoluteProduct (abs_mul abs_nonnegative)
open RationalAlgebra (multiply_commutative multiply_congr)
open RationalArgmin (rationalLE subst_rationalLE rationalLE_congr transitive)
open RationalArithmetic (multiply multiply_monotone)
open RationalDivision (rationalEq_symm rationalEq_trans rationalEq_of_eq rationalEq_multiply_one_left)
open RationalFiniteSum (sum_monotone termwiseLE subst_term)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalMatrixAlgebra (identityMat matEq_at matMul_congr_left matMul_id_right matMul_cell)
open RationalMatrixTraceAndProjectors (matTrace)
open RationalOrderLaws (rationalLE_of_rationalEq rationalLE_mul_nonneg)
open RationalPositiveDefiniteEquivalence (posSemiDef)
open RationalPositiveDefiniteInverse (quadForm)
open RationalRepresentationOrder (nonneg_num_of_rationalLE_zero)
open RationalRowSpanGaussianEmbedding (columnBody column_body_at)
open RationalSumConstants (constantBody sum_constant term_constant)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {H v m : PTm n}

def unitCube (v m : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    rationalLE (scalarAbs (cell (Syn.shift v) (var 0) zero)) scalarOne)

ipra_subst unitCube [subst_rationalLE,subst_scalarAbs,subst_cell,subst_scalarOne]

private theorem square_le_one {x : PTm n}
    (h : Γ ⊢[PRAAx] rationalLE (scalarAbs x) scalarOne) :
    Γ ⊢[PRAAx] rationalLE (multiply x x) scalarOne :=
  transitive (le_abs _) (rationalLE_of_rationalEq (rationalEq_symm (abs_mul x x))
    (rationalEq_multiply_one_left _) (rationalLE_mul_nonneg
      (abs_nonnegative x) (abs_nonnegative x) h h))

theorem normSq_le_dim (cube : Γ ⊢[PRAAx] unitCube v m) :
    Γ ⊢[PRAAx] rationalLE (quadForm (identityMat m) v m) (natCode m) := by
  let u := transpose v m one
  have pos : Γ ⊢[PRAAx] lt zero one := le_refl one
  have collapse := matEq_at (matMul_congr_left v one m one (matMul_id_right u one m)) pos pos
  have count := sum_constant (Γ := Γ) m scalarOne
    (RationalNormalForm.normalize_well_formed _ _ (le_refl one))
  refine rationalLE_of_rationalEq
    (rationalEq_symm (rationalEq_trans collapse (rationalEq_of_eq
      (matMul_cell u v one m one zero zero pos pos))))
    (rationalEq_trans (rationalEq_of_eq count) (rationalEq_multiply_one_left (natCode m)))
    (sum_monotone columnBody constantBody m (columnData v (entry u zero) zero) scalarOne ?_)
  unfold termwiseLE u
  ipra_enter [hi] using [subst_term,subst_columnData,subst_transpose,subst_entry,subst_scalarOne]
  ipra_scope i sh Δ shifting [v,m]
  rw [term_constant]
  have tr := transpose_lookup v' m' one zero i (le_refl one) hi
  exact rationalLE_congr ((column_body_at _ _ _ _).eqTrans
    (multiply_congr tr (.eqRefl _))).eqSymm (.eqRefl _) (square_le_one (cube.allOpen.wk.impE hi))

theorem quadForm_le_dim_trace (sym : Γ ⊢[PRAAx] symmetric H m)
    (psd : Γ ⊢[PRAAx] posSemiDef H m) (cube : Γ ⊢[PRAAx] unitCube v m) :
    Γ ⊢[PRAAx] rationalLE (quadForm H v m) (multiply (natCode m) (matTrace H m)) :=
  transitive (quadForm_le_trace_normSq sym psd)
    (rationalLE_congr (.eqRefl _) (multiply_commutative _ _)
      (multiply_monotone _ _ _ (nonneg_num_of_rationalLE_zero (posSemiDef_trace_nonneg psd))
        (normSq_le_dim cube)))

#print axioms subst_unitCube
#print axioms normSq_le_dim
#print axioms quadForm_le_dim_trace

end LeanProofs.IPRA.Analysis.RationalSpectralAndTraceBounds
