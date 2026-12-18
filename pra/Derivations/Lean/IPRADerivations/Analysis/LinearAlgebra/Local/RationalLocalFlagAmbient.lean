import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalFlagRestriction

/-! # Transport an ambient flag to a family of coordinate matrices

The k columns of E may be given in a much larger ambient space.
A coordinate change that recovers E preserves its triangular
action and the eigenvalue on each one-dimensional quotient. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalLocalFlag

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_refl)
open RationalLocalDefect (matEq_subMat matMul_subMat_cols)
open RationalLocalInversion (scaleMat_congr_matEq scaleMat_mul_left)
open RationalMatrixAlgebra
open RationalTriangularDeterminant (upperTriangular subst_upperTriangular)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A K Q E T S m k i j a : PTm n}

def ambientFlag (A E T S m k : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶
    let h := Syn.shift m
    let r := Syn.shift k
    let B := entry (Syn.shift T) (var 0)
    matEq (matMul (entry (Syn.shift A) (var 0)) (Syn.shift E) h h r)
      (matMul (Syn.shift E) B h r r) h r ⋏ upperTriangular B r ⋏
      rationalEq (cell B (var 0) (var 0)) (cell (Syn.shift S) (var 0) (var 0)))

ipra_subst ambientFlag [subst_matEq,subst_matMul,subst_entry,subst_upperTriangular,
  subst_rationalEq,subst_cell,Syn.subst_shift,Syn.shift_subst]

theorem family_flag (h : Γ ⊢[PRAAx] recovered K Q E m k k)
    (act : Γ ⊢[PRAAx] ambientFlag A E T S m k) :
    Γ ⊢[PRAAx] flagActs (family K Q A m k) (matMul Q E k m k) T S k := by
  unfold flagActs
  ipra_enter [hi] with [h] using [subst_matEq,subst_matMul,subst_entry,subst_upperTriangular,
    subst_rationalEq,subst_cell,subst_family,subst_recovered]
  have t := act.allOpen.wk.impE hi
  refine .andI ?_ t.andE₂
  exact matEq_trans (family_apply _ h hi)
    (matEq_trans (matMul_congr_right _ _ _ _ t.andE₁) (matEq_symm (matMul_assoc _ _ _ _ _ _ _)))

def ambientEigen (A E S m k : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶ Fm.all (lt (var 0) (Syn.shift (Syn.shift k)) ⟶
    onColumn (entry (Syn.shift (Syn.shift A)) (var 1)) (Syn.shift (Syn.shift E))
      (Syn.shift (Syn.shift m)) (var 0) (cell (Syn.shift (Syn.shift S)) (var 1) (var 0))))

ipra_subst ambientEigen [subst_onColumn,subst_cell,subst_entry,Syn.shift_subst,Syn.subst_shift]

theorem family_column (h : Γ ⊢[PRAAx] recovered K Q E m k k)
    (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k)
    (act : Γ ⊢[PRAAx] onColumn (entry A i) E m j a) :
    Γ ⊢[PRAAx] onColumn (entry (family K Q A m k) i) (matMul Q E k m k) k j a := by
  have w : Γ ⊢[PRAAx] le (j+one) k := by ipra_le! with [hj] using [lt]
  have r : Γ ⊢[PRAAx] le (zero+k) k := le_congr (zero_add _).eqSymm (.eqRefl _) (le_refl _)
  have col := matMul_subMat_cols (Γ := Γ) Q E k m j one k w
  refine matEq_trans (matMul_subMat_cols _ _ _ _ _ _ _ w) ?_
  refine matEq_trans (matEq_subMat r w (family_apply A h hi)) ?_
  refine matEq_trans (matEq_symm (matMul_subMat_cols _ _ _ _ _ _ _ w)) ?_
  have eq := matEq_trans (matEq_symm (matMul_subMat_cols (entry A i) E m m j one k w)) act
  exact matEq_trans (matMul_congr_right _ _ _ _ eq)
    (matEq_trans (scaleMat_mul_left _ _ _ _ _ _) (scaleMat_congr_matEq (rationalEq_refl _) col))

theorem family_eigen (h : Γ ⊢[PRAAx] recovered K Q E m k k)
    (act : Γ ⊢[PRAAx] ambientEigen A E S m k) :
    Γ ⊢[PRAAx] eigenRows (family K Q A m k) (matMul Q E k m k) S k := by
  unfold eigenRows
  ipra_enter [hi,hj] with [h] using [subst_onColumn,subst_cell,subst_entry,
    subst_matMul,subst_family,subst_recovered]
  have row := (act.allOpen.wk.impE Prf.hyp0).allOpen
  simp only [List.map_cons,List.map_map,Fm.shift,subst_lt,Syn.shift,Syn.subst_var,
    Fin.succ_zero_eq_one] at row
  exact family_column h hi hj (row.wk.impE hj)

theorem family_acts (h : Γ ⊢[PRAAx] recovered K Q E m k k)
    (act : Γ ⊢[PRAAx] ambientEigen A E S m k ⋎ ambientFlag A E T S m k) :
    let G := family K Q A m k
    let X := matMul Q E k m k
    Γ ⊢[PRAAx] eigenRows G X S k ⋎ flagActs G X T S k := by
  intro G X
  ipra_cases act as [e,f] with [h]
  · exact .orI₁ (family_eigen h e)
  · exact .orI₂ (family_flag h f)

#print axioms family_flag
#print axioms family_eigen
#print axioms family_acts

end LeanProofs.IPRA.Analysis.RationalLocalFlag
