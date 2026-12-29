import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnList
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicColumns

/-! # Standard columns detect equality of rectangular matrices

It suffices to test the two maps on the columns of the identity.
In particular, applying a packed list of columns to a standard
vector returns the vector supplied by the column program. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.Analysis.RationalColumnList

open_ipra


open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalArgmin (subst_rationalEq)
open RationalCyclicAction (standard_column)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (colVec subst_colVec colVec_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B r m j : PTm n}

def axis (m j : PTm n) := colVec (identityMat m) m j

ipra_subst axis [subst_colVec,subst_identityMat]

theorem apply_axis (D : PTm 2) (r x : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] matEq (matMul (pack D r m x) (axis m j) r m one) (inst2 D j x) r one :=
  matEq_trans (standard_column _ _ _ _ hj) (column D r x hj)

def sameOnAxes (A B r m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    let v := axis (Syn.shift m) (var 0)
    let f := fun X => matMul (Syn.shift X) v (Syn.shift r) (Syn.shift m) one
    matEq (f A) (f B) (Syn.shift r) one)

ipra_subst sameOnAxes [Syn.shift_subst,Syn.subst_shift,subst_matEq,subst_matMul,subst_axis]

theorem sameOnAxes.at_column (h : Γ ⊢[PRAAx] sameOnAxes A B r m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] matEq (colVec A r j) (colVec B r j) r one := by
  ipra_specialize h at j as e with [hj] using [sameOnAxes,subst_matEq,subst_matMul,subst_axis]
  exact ipra_chain matEq_trans with matEq_symm [← standard_column A r m j hj,e,standard_column B r m j hj]

theorem sameOnAxes.equal (h : Γ ⊢[PRAAx] sameOnAxes A B r m) :
    Γ ⊢[PRAAx] matEq A B r m := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [h] using [subst_sameOnAxes,subst_cell,subst_rationalEq]
  ipra_scope [i,j] _ Δ shifting [A,B,r]
  have c := matEq_at (sameOnAxes.at_column h hj) hi (j := zero) (le_refl one)
  exact rationalEq_trans (rationalEq_of_eq (colVec_at A' r' j i hi).eqSymm)
    (rationalEq_trans c (rationalEq_of_eq (colVec_at B' r' j i hi)))

#print axioms apply_axis
#print axioms sameOnAxes.at_column
#print axioms sameOnAxes.equal

end LeanProofs.IPRA.Analysis.RationalColumnList
