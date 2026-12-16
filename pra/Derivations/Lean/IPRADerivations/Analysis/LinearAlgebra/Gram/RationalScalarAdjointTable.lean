import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarBasisTest

/-! # Scalar action on the dual space

Column h*k+j stores column k of the transpose of the scalar action
twisted by C at the jth basis vector. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_trans rationalEq_of_eq)
open RationalKroneckerProduct (kron_lt_mul lt_factor_right)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (stdCol subst_stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {h j : PTm n}

def scalarDual (K C u h j : PTm n) :=
  transpose (scalarAt K u h (matMul C (stdCol h j) h h one)) u u

ipra_subst scalarDual [subst_transpose,subst_scalarAt,subst_matMul,subst_stdCol]

private def adjointBody : PTm 3 :=
  let K := fstT (fstT (var 2))
  let C := sndT (fstT (var 2))
  let u := fstT (sndT (var 2))
  let d := sndT (sndT (var 2))
  cell (scalarDual K C u d (rem (var 1) d)) (var 0) (quo (var 1) d)

def adjointTable (K C u h : PTm n) :=
  table adjointBody u (u*h) (pairT (pairT K C) (pairT u h))

ipra_subst adjointTable [subst_table]

theorem adjointTable_at (K C u h i c : PTm n) (hi : Γ ⊢[PRAAx] lt i u)
    (hc : Γ ⊢[PRAAx] lt c (u*h)) :
    Γ ⊢[PRAAx] cell (adjointTable K C u h) i c ≐
      cell (scalarDual K C u h (rem c h)) i (quo c h) := by
  refine (table_lookup adjointBody u (u*h) (pairT (pairT K C) (pairT u h)) i c hi hc).eqTrans ?_
  simp only [adjointBody,subst_cell,subst_scalarDual,
    subst_fstT,subst_sndT,rem,quo,subst_ap2,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two]
  ipra_rw* [fst_pair,snd_pair] using [subst_cell,subst_scalarDual]

private theorem dual_congr (K C u h : PTm n) {j k : PTm n} (e : Γ ⊢[PRAAx] j ≐ k) :
    Γ ⊢[PRAAx] scalarDual K C u h j ≐ scalarDual K C u h k := by
  ipra_rw [e] using [subst_scalarDual]

theorem adjointTable_read (K C u h i k j : PTm n) (hi : Γ ⊢[PRAAx] lt i u)
    (hk : Γ ⊢[PRAAx] lt k u) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] cell (adjointTable K C u h) i (h*k+j) ≐
      cell (scalarDual K C u h j) i k := by
  have hc := kron_lt_mul hk hj
  have qr := div_mod_unique_at (lt_factor_right hc) (.eqRefl (h*k+j)) hj
  refine (adjointTable_at K C u h i _ hi hc).eqTrans ?_
  exact cell_congr (dual_congr K C u h qr.andE₂) (.eqRefl i) qr.andE₁

private theorem adjoint_pick_at {u i k : PTm n} (K C : PTm n)
    (hi : Γ ⊢[PRAAx] lt i u) (hk : Γ ⊢[PRAAx] lt k u) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] RationalArgmin.rationalEq
      (cell (matMul (adjointTable K C u h) (pick u h j) u (u*h) u) i k)
      (cell (scalarDual K C u h j) i k) :=
  rationalEq_trans (pick_read (adjointTable K C u h) hi hk hj)
    (rationalEq_of_eq (adjointTable_read K C u h i k j hi hk hj))

theorem adjointTable_pick (K C u : PTm n) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] matEq (scalarAt (adjointTable K C u h) u h (stdCol h j))
      (transpose (scalarAt K u h (matMul C (stdCol h j) h h one)) u u) u u := by
  change Γ ⊢[PRAAx] matEq (matMul (adjointTable K C u h) (pick u h j) u (u*h) u)
    (scalarDual K C u h j) u u
  unfold matEq matEqRow
  ipra_enter [hi,hk] with [hj] using [subst_cell,subst_rationalEq,subst_adjointTable,
    subst_scalarDual,subst_matMul,subst_pick]
  exact adjoint_pick_at _ _ hi hk hj

#print axioms adjointTable_pick

end LeanProofs.IPRA.Analysis.RationalSplitColumn
