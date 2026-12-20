import IPRADerivations.Analysis.LinearAlgebra.Matrices.TableLookupTactic

/-! # Tests for reading entries of tables with symbolic dimensions -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.TableLookupTests

open_ipra
open GaussianRationalFiberVandermonde (table)
open GaussianPolynomialDeterminantTerms (cell)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i j M N : PTm n}

private def body : PTm 3 := (var 0 + fstT (var 2)) * (var 1 + sndT (var 2))

private def products (x y M N : PTm n) := table body M N (pairT x y)

example (x y : PTm n) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (products x y M N) i j ≐ (i+x)*(j+y) := by
  fail_if_success ipra_table hj hi [body]
  ipra_table hi hj [body]

example (x : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (table (var 0 + var 2) one N x) zero j ≐ zero + x := by
  ipra_table (le_refl one) hj

end LeanProofs.IPRA.Analysis.TableLookupTests
