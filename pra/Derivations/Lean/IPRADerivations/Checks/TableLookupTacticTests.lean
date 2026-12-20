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

-- Both arguments of a symbolic program contain projections.
private def nested (f : PTm 2) : PTm 3 :=
  inst2 f (fstT (var 2) + var 0) (sndT (var 2) + var 1)

example (f : PTm 2) (x y : PTm n) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (table (nested f) M N (pairT x y)) i j ≐ inst2 f (x+i) (y+j) := by
  ipra_table hi hj [nested, subst_inst2]

-- Further arithmetic may be needed after the projections have reduced.
example (f : PTm 2) (x y z : PTm n) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N)
    (h : Γ ⊢[PRAAx] inst2 f (x+i) (y+j) ≐ z) :
    Γ ⊢[PRAAx] cell (table (nested f) M N (pairT x y)) i j ≐ z := by
  ipra_table hi hj [nested, subst_inst2]
  exact h

end LeanProofs.IPRA.Analysis.TableLookupTests
