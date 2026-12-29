import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixScalingLaws
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBlockTriangular
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.SpecializeTactic

/-! # Agreement on the final rows of rational matrices

Rows with index at least k agree entry by entry. The cutoff may
exceed the dimension, so the estimates compose by ordinary addition
without a separate truncation convention. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 16700

namespace LeanProofs.IPRA.Analysis.RationalMatrixAlgebra

open_ipra


open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalBlockTriangular (matAdd subst_matAdd matAdd_at)
open RationalDivision (rationalEq_trans rationalEq_add_congr rationalEq_multiply_congr rationalEq_refl)
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B C D m k l i j : PTm n}

def rowsFrom (A B m k : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ le (Syn.shift k) (var 0) ⟶
    matEqRow (Syn.shift A) (Syn.shift B) (Syn.shift m) (var 0))

ipra_subst rowsFrom [Syn.shift_subst,Syn.subst_shift,subst_matEqRow]

theorem rowsFrom.row (h : Γ ⊢[PRAAx] rowsFrom A B m k)
    (hi : Γ ⊢[PRAAx] lt i m) (hk : Γ ⊢[PRAAx] le k i) :
    Γ ⊢[PRAAx] matEqRow A B m i := by
  ipra_elim h at i with [hi,hk] using [rowsFrom,subst_matEqRow]

theorem rowsFrom.entryAt (h : Γ ⊢[PRAAx] rowsFrom A B m k)
    (hi : Γ ⊢[PRAAx] lt i m) (hk : Γ ⊢[PRAAx] le k i) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] rationalEq (cell A i j) (cell B i j) := by
  have r := rowsFrom.row h hi hk
  ipra_elim r at j with [hj] using [matEqRow,subst_rationalEq,subst_cell]

theorem rowsFrom.of_matEq (k : PTm n) (e : Γ ⊢[PRAAx] matEq A B m m) :
    Γ ⊢[PRAAx] rowsFrom A B m k := by
  unfold rowsFrom
  ipra_enter [hi] using [subst_matEqRow]
  exact .impI (e.allOpen.wk.impE hi).wk

theorem rowsFrom.weaken (h : Γ ⊢[PRAAx] rowsFrom A B m k) (e : Γ ⊢[PRAAx] le k l) :
    Γ ⊢[PRAAx] rowsFrom A B m l := by
  unfold rowsFrom
  ipra_enter [hi,hl] with [h,e] using [subst_rowsFrom,subst_matEqRow]
  exact rowsFrom.row h hi (le_trans e hl)

theorem rowsFrom.congr (h : Γ ⊢[PRAAx] rowsFrom B C m k)
    (ab : Γ ⊢[PRAAx] matEq A B m m) (cd : Γ ⊢[PRAAx] matEq C D m m) :
    Γ ⊢[PRAAx] rowsFrom A D m k := by
  unfold rowsFrom matEqRow
  ipra_enter [hi,hk,hj] with [h,ab,cd] using [subst_rowsFrom,subst_matEq,subst_rationalEq,subst_cell]
  exact rationalEq_trans (matEq_at ab hi hj)
    (rationalEq_trans (rowsFrom.entryAt h hi hk hj) (matEq_at cd hi hj))

theorem rowsFrom.add (h : Γ ⊢[PRAAx] rowsFrom A B m k) (g : Γ ⊢[PRAAx] rowsFrom C D m k) :
    Γ ⊢[PRAAx] rowsFrom (matAdd A C m m) (matAdd B D m m) m k := by
  unfold rowsFrom matEqRow
  ipra_enter [hi,hk,hj] with [h,g] using [subst_rowsFrom,subst_matAdd,subst_rationalEq,subst_cell]
  exact rationalEq_of_lookups (matAdd_at _ _ _ _ _ _ hi hj) (matAdd_at _ _ _ _ _ _ hi hj)
    (rationalEq_add_congr (rowsFrom.entryAt h hi hk hj) (rowsFrom.entryAt g hi hk hj))

theorem rowsFrom.scale (c : PTm n) (h : Γ ⊢[PRAAx] rowsFrom A B m k) :
    Γ ⊢[PRAAx] rowsFrom (scaleMat c A m m) (scaleMat c B m m) m k := by
  unfold rowsFrom matEqRow
  ipra_enter [hi,hk,hj] with [h] using [subst_rowsFrom,subst_scaleMat,subst_rationalEq,subst_cell]
  exact rationalEq_of_lookups (scaleMat_at _ _ _ _ _ _ hi hj) (scaleMat_at _ _ _ _ _ _ hi hj)
    (rationalEq_multiply_congr (rationalEq_refl _) (rowsFrom.entryAt h hi hk hj))

#print axioms rowsFrom.row
#print axioms rowsFrom.entryAt
#print axioms rowsFrom.of_matEq
#print axioms rowsFrom.weaken
#print axioms rowsFrom.congr
#print axioms rowsFrom.add
#print axioms rowsFrom.scale

end LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
