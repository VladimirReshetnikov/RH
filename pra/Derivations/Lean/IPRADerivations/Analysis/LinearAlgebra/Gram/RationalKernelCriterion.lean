import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelColumn
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalProductKernel
import IPRADerivations.Core.BindTactic

/-! # A determinant criterion using the columns of an explicit kernel matrix

The column index comes first so a proof can handle one vector at a time.
Recoding the entries allows arbitrary input representations. -/

set_option autoImplicit false
set_option maxHeartbeats 580000

namespace LeanProofs.IPRA.Analysis.RationalKernelColumn

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (subst_rationalEq)
open RationalBlockTriangular (zeroMat zeroMat_at subst_zeroMat)
open RationalDivision (rationalEq_of_eq rationalEq_recode rationalEq_symm rationalEq_trans)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalInnerInverse (kernel nonzero_of_kernel_zero)
open RationalMatrixAlgebra (matEq matEqRow)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A X N K : PTm n}

def zeroColumn (X N j : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    inst2 column (var 0) (pairT (Syn.shift X) (Syn.shift j)) ≐ scalarZero)
ipra_subst zeroColumn [Syn.subst_shift,Syn.shift_subst,subst_inst2,subst_pairT,subst_scalarZero]

def zeroColumns (X N K : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift K) ⟶ zeroColumn (Syn.shift X) (Syn.shift N) (var 0))
ipra_subst zeroColumns [Syn.subst_shift,Syn.shift_subst,subst_zeroColumn]

theorem zeroColumns_at {i j : PTm n} (h : Γ ⊢[PRAAx] zeroColumns X N K)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] inst2 column i (pairT X j) ≐ scalarZero := by
  ipra_elim h at j with [hj] using [zeroColumns,subst_zeroColumn]
    at i with [hi] using [zeroColumn,subst_inst2,subst_pairT,subst_scalarZero]

theorem matEq_zero_of_columns (h : Γ ⊢[PRAAx] zeroColumns X N K) :
    Γ ⊢[PRAAx] matEq X (zeroMat N K) N K := by
  unfold matEq matEqRow
  ipra_bind i hi, j hj with [h] shifting [X,N,K] using
    [subst_zeroColumns,subst_rationalEq,subst_cell,subst_zeroMat]
  refine rationalEq_trans (rationalEq_symm (rationalEq_recode (cell X' i j))) (rationalEq_of_eq ?_)
  exact ipra_chain [← column_at X' j i, zeroColumns_at h hi hj, ← zeroMat_at N' K' i j hi hj]

/-- It suffices to test the particular columns supplied by the inner inverse. -/
theorem nonzero_of_kernel_columns (h : Γ ⊢[PRAAx] zeroColumns (kernel A N N) N N) :
    Γ ⊢[PRAAx] nonzero (determinant A N) :=
  nonzero_of_kernel_zero (matEq_zero_of_columns h)

#print axioms zeroColumns_at
#print axioms matEq_zero_of_columns
#print axioms nonzero_of_kernel_columns

end LeanProofs.IPRA.Analysis.RationalKernelColumn
