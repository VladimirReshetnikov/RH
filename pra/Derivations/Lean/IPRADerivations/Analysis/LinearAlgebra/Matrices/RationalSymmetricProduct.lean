import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBasisAction

/-! # Columns of the regular representation of a symmetric multiplication table -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalSymmetricProduct

open_ipra

open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalAlgebra (multiply_commutative)
open RationalArgmin (rationalEq subst_rationalEq rationalEq_congr)
open RationalDivision (rationalEq_trans rationalEq_symm rationalEq_of_eq rationalEq_refl
  rationalEq_multiply_congr)
open RationalFiniteSum (sum_ext termwiseEq)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (colOfMat subst_colOfMat colOfMat_at regRep regRep_at
  regRepCell subst_regRep inst2_regRepBody matMul_cell_eq_ratSum inst2_matMulSumBody)
open private lt_one_eq_zero from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm

variable {n : ℕ} {Γ : List (Fm PTm n)} {E h i j k : PTm n}

/-- For fixed j it suffices that the j-th basis vector commutes with each basis vector. -/
def symmetricAt (E h j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift h) ⟶
    matEq (colOfMat (entry (Syn.shift E) (var 0)) (Syn.shift j) (Syn.shift h))
      (colOfMat (entry (Syn.shift E) (Syn.shift j)) (var 0) (Syn.shift h)) (Syn.shift h) one)

ipra_subst symmetricAt [Syn.subst_shift,Syn.shift_subst,subst_matEq,subst_colOfMat,subst_entry]

theorem exchange (sym : Γ ⊢[PRAAx] symmetricAt E h j)
    (hi : Γ ⊢[PRAAx] lt i h) (hk : Γ ⊢[PRAAx] lt k h) :
    Γ ⊢[PRAAx] rationalEq (cell (entry E k) i j) (cell (entry E j) i k) := by
  have cols : Γ ⊢[PRAAx] matEq (colOfMat (entry E k) j h) (colOfMat (entry E j) k h) h one := by
    ipra_elim sym at k with [hk] using [symmetricAt,subst_matEq,subst_colOfMat,subst_entry]
  exact rationalEq_congr (colOfMat_at _ _ _ _ hi) (colOfMat_at _ _ _ _ hi)
    (matEq_at cols hi (le_refl one))

theorem regular_at (x : PTm n) (sym : Γ ⊢[PRAAx] symmetricAt E h j)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] rationalEq (cell (regRep E h x) i j)
      (cell (matMul (entry E j) x h h one) i zero) := by
  refine rationalEq_trans (rationalEq_of_eq (regRep_at _ _ _ _ _ hi hj))
    (rationalEq_trans ?_ (rationalEq_symm (matMul_cell_eq_ratSum _ _ h h one i zero hi (le_refl one))))
  unfold regRepCell
  refine rationalEq_of_eq (sum_ext _ _ h _ _ ?_)
  unfold termwiseEq
  ipra_enter [hk] with [sym,hi] using [subst_pairT,subst_entry,subst_symmetricAt]
  refine rationalEq_trans (rationalEq_of_eq ((inst2_regRepBody _ _ _ _ _).eqTrans
    (multiply_commutative _ _))) ?_
  exact rationalEq_trans (rationalEq_multiply_congr (exchange sym hi hk) (rationalEq_refl _))
    (rationalEq_of_eq (inst2_matMulSumBody _ _ _ _ _).eqSymm)

theorem regular_col (x : PTm n) (sym : Γ ⊢[PRAAx] symmetricAt E h j) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] matEq (colOfMat (regRep E h x) j h) (matMul (entry E j) x h h one) h one := by
  unfold matEq matEqRow
  ipra_enter [hi,hz] with [sym,hj] using [subst_rationalEq,subst_cell,subst_colOfMat,subst_regRep,
    subst_matMul,subst_entry,subst_symmetricAt]
  ipra_rw [lt_one_eq_zero hz] using [subst_rationalEq,subst_cell]
  exact rationalEq_trans (rationalEq_of_eq (colOfMat_at _ _ _ _ hi)) (regular_at _ sym hi hj)

#print axioms regular_col

end LeanProofs.IPRA.Analysis.RationalSymmetricProduct
