import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalQuarterTurn
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalNonnegativeFiniteSums

/-! # The squared norm of a rational column

For the two identity metrics the Hilbert–Schmidt norm squared is
the sum of the squares of the entries. In particular it bounds
each entry squared, with no dimension factor. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 19800

namespace LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities

open_ipra


open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowIndependence (transpose transpose_lookup subst_transpose)
open RationalArgmin (rationalEq rationalLE rationalLE_congr subst_rationalLE)
open RationalArithmetic (multiply subst_multiply)
open RationalConvexSecants (nonnegative)
open RationalDivision (rationalEq_trans rationalEq_of_eq rationalEq_symm)
open RationalFiniteCauchySchwarz (nonnegativeRows)
open RationalFiniteSum (sum)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace_congr_matEq)
open RationalNonnegativeFiniteSums (entry_le_sum)
open RationalOrderLaws (rationalLE_of_rationalEq_right sq_nonneg)
open RationalOrthogonalBasis (matTrace_one)
open RationalRealification (adjoint_id_metric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m i : PTm n}

def columnSquares : PTm 2 :=
  let a := cell (var 1) (var 0) zero
  multiply a a

theorem columnSquares_at (A i : PTm n) :
    Γ ⊢[PRAAx] inst2 columnSquares i A ≐ multiply (cell A i zero) (cell A i zero) := by
  ipra_eval! [columnSquares,subst_multiply,subst_cell]

theorem columnSquares_nonnegative (A m : PTm n) :
    Γ ⊢[PRAAx] nonnegativeRows columnSquares m A := by
  unfold nonnegativeRows nonnegative
  ipra_enter [_hi] using [subst_rationalLE,subst_inst2,GaussianRationalSyntheticBounds.subst_natCode]
  ipra_rw [columnSquares_at] using [subst_rationalLE]
  exact sq_nonneg _

theorem column_gram (A m : PTm n) :
    Γ ⊢[PRAAx] cell (matMul (transpose A m one) A one m one) zero zero ≐
      sum columnSquares m A := by
  refine matMul_cell_eq_sum columnSquares A (le_refl one) (le_refl one) ?_
  ipra_enter [hi] using [subst_inst2,subst_multiply,subst_cell,subst_transpose]
  exact (columnSquares_at _ _).eqTrans (RationalAlgebra.multiply_congr
    (transpose_lookup _ _ _ _ _ (le_refl one) hi).eqSymm (.eqRefl _))

theorem column_energy (A m : PTm n) :
    Γ ⊢[PRAAx] rationalEq (hsNormSq (identityMat m) (identityMat one) A m one)
      (sum columnSquares m A) := by
  have e := matTrace_congr_matEq (matMul_congr_left A one m one (adjoint_id_metric (Γ := Γ) A m one))
  exact ipra_chain rationalEq_trans [rationalEq_of_eq e,matTrace_one _,rationalEq_of_eq (column_gram A m)]

theorem entry_square_le_energy (A : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] rationalLE (multiply (cell A i zero) (cell A i zero))
      (hsNormSq (identityMat m) (identityMat one) A m one) := by
  have h := entry_le_sum columnSquares i m A hi (columnSquares_nonnegative A m)
  exact rationalLE_of_rationalEq_right (rationalEq_symm (column_energy A m))
    (rationalLE_congr (columnSquares_at A i) (.eqRefl _) h)

#print axioms columnSquares_at
#print axioms columnSquares_nonnegative
#print axioms column_gram
#print axioms column_energy
#print axioms entry_square_le_energy

end LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities
