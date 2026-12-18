import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalActionColumns

/-! # Testing products on a horizontal concatenation

The number of rows may be unrelated to the width of a block.
Comparing all block columns suffices for matrix equality, even for
an empty family or blocks of width zero. -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 12500

namespace LeanProofs.IPRA.Analysis.RationalBlockRank

open_ipra
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalArgmin (subst_rationalEq)
open RationalBlockMatrices (subMat_at)
open RationalBlockTriangular (zeroMat subst_zeroMat matMul_zero_left)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalKroneckerProduct (kron_quo_lt lt_factor_right)
open RationalMatrixAlgebra
open RationalProjectedEnergy (horizontal subst_horizontal horizontal_selector)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B m k r N x i : PTm n} {U : PTm 2}

def columnTests (A B r N k : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    let j := selector (Syn.shift N) (Syn.shift k) (var 0)
    let t := Syn.shift N * Syn.shift k
    matEq (matMul (Syn.shift A) j (Syn.shift r) t (Syn.shift k))
      (matMul (Syn.shift B) j (Syn.shift r) t (Syn.shift k)) (Syn.shift r) (Syn.shift k))

ipra_subst columnTests [subst_matEq,subst_matMul,subst_selector,Syn.shift_subst,Syn.subst_shift]

theorem columnTests_at (h : Γ ⊢[PRAAx] columnTests A B r N k) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] matEq (matMul A (selector N k i) r (N*k) k)
      (matMul B (selector N k i) r (N*k) k) r k := by
  ipra_elim h at i with [hi] using [columnTests,subst_matEq,subst_matMul,subst_selector]

theorem matEq_of_columnTests (h : Γ ⊢[PRAAx] columnTests A B r N k) :
    Γ ⊢[PRAAx] matEq A B r (N*k) := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [h] using [subst_columnTests,subst_cell,subst_rationalEq]
  ipra_scope [i,j] _ Δ shifting [A,B,k,r]
  have w := kron_quo_lt hj
  have remj := div_mod_at (Γ := Δ) (x := j) (lt_factor_right hj)
  have code := remj.andE₁.eqTrans (congrAdd (mul_comm k' _) (.eqRefl _))
  have eq := matEq_trans (matEq_symm (column A' r' k' w))
    (matEq_trans (columnTests_at h w) (column B' r' k' w))
  have atCol (T : PTm _) := (subMat_at (Γ := Δ) T zero (quo j k'*k') r' k' i _ hi remj.andE₂).eqTrans
    (cell_congr (.eqRefl _) (zero_add _) code.eqSymm)
  exact rationalEq_trans (rationalEq_of_eq (atCol A').eqSymm)
    (rationalEq_trans (matEq_at eq hi remj.andE₂) (rationalEq_of_eq (atCol B')))

def killsEach (U : PTm 2) (A r m k N x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    matEq (matMul (Syn.shift A) (inst2 U (var 0) (Syn.shift x))
      (Syn.shift r) (Syn.shift m) (Syn.shift k))
      (zeroMat (Syn.shift r) (Syn.shift k)) (Syn.shift r) (Syn.shift k))

ipra_subst killsEach [subst_matEq,subst_matMul,subst_inst2,subst_zeroMat,Syn.shift_subst,Syn.subst_shift]

theorem horizontal_zero (h : Γ ⊢[PRAAx] killsEach U A r m k N x) :
    Γ ⊢[PRAAx] matEq (matMul A (horizontal U m k N x) r m (N*k))
      (zeroMat r (N*k)) r (N*k) := by
  apply matEq_of_columnTests
  unfold columnTests
  ipra_enter [hi] using [subst_selector,subst_matEq,subst_matMul,subst_horizontal,subst_zeroMat]
  have part := h.allOpen.wk.impE hi
  refine matEq_trans (matMul_assoc _ _ _ _ _ _ _) ?_
  exact matEq_trans (matMul_congr_right _ _ _ _ (horizontal_selector U _ _ _ hi))
    (matEq_trans part (matEq_symm (matMul_zero_left _ _ _ _)))

theorem zero_at_block (h : Γ ⊢[PRAAx] matEq (matMul A (horizontal U m k N x) r m (N*k))
    (zeroMat r (N*k)) r (N*k)) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] matEq (matMul A (inst2 U i x) r m k) (zeroMat r k) r k :=
  matEq_trans (matMul_congr_right _ _ _ _ (matEq_symm (horizontal_selector U _ _ _ hi)))
    (matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
      (matEq_trans (matMul_congr_left _ _ _ _ h) (matMul_zero_left _ _ _ _)))

#print axioms matEq_of_columnTests
#print axioms horizontal_zero
#print axioms zero_at_block

end LeanProofs.IPRA.Analysis.RationalBlockRank
