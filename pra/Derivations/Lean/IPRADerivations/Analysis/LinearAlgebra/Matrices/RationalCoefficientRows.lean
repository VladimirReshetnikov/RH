import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGraphSlices
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKroneckerProduct

/-! # One row matrix for all coefficients of a polynomial table

Put the rows of degree u at positions u*h through u*h+h-1.
A constant right change on this matrix computes all coefficients
of the changed polynomial table, with literal equality of codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1220000
set_option maxRecDepth 18700

namespace LeanProofs.IPRA.Analysis.RationalGraphColumns

open_ipra


open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table)
open RationalArithmetic (subst_multiply)
open RationalKroneckerProduct (lt_factor_right)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {h k r d u i j : PTm n}

private def rowsBody : PTm 3 :=
  let h := fstT (var 2)
  entry (cell (sndT (var 2)) (rem (var 0) h) (var 1)) (quo (var 0) h)

def coefficientRows (A h k d : PTm n) :=
  table rowsBody (succ d*h) k (pairT h A)

ipra_subst coefficientRows [subst_table]

theorem coefficient_at (A : PTm n) (hu : Γ ⊢[PRAAx] lt u (succ d))
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (coefficientRows A h k d) (u*h+i) j ≐ entry (cell A i j) u := by
  have hr := Order.mul_add_lt_mul hu hi
  have qr := div_mod_unique_at (lt_factor_right hr) (congrAdd (mul_comm u h) (.eqRefl _)) hi
  have raw : Γ ⊢[PRAAx] cell (coefficientRows A h k d) (u*h+i) j ≐
      entry (cell A (rem (u*h+i) h) j) (quo (u*h+i) h) := by
    ipra_table hr hj [rowsBody,subst_entry,subst_cell,rem,quo]
  exact raw.eqTrans (entry_congr (cell_congr (.eqRefl _) qr.andE₂ (.eqRefl _)) qr.andE₁)

theorem changed_coefficient (A B k : PTm n) (hu : Γ ⊢[PRAAx] lt u (succ d))
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] entry (cell (changeTable A B h k r d) i j) u ≐
      cell (matMul (coefficientRows A h k d) B (succ d*h) k r) (u*h+i) j := by
  refine (changeTable_at A B k hi hj hu).eqTrans
    (matMul_cell_ext hi hj (Order.mul_add_lt_mul hu hi) hj ?_)
  ipra_enter [ht] with [hu,hi] using [subst_cell,subst_multiply,subst_slice,subst_coefficientRows]
  exact RationalAlgebra.multiply_congr
    ((slice_at _ _ hi ht).eqTrans (coefficient_at _ hu hi ht).eqSymm) (.eqRefl _)

#print axioms coefficient_at
#print axioms changed_coefficient

end LeanProofs.IPRA.Analysis.RationalGraphColumns
