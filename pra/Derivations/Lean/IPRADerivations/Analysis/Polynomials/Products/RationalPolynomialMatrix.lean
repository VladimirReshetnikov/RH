import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRowIndependence
import IPRADerivations.Analysis.Polynomials.Products.RationalPolynomialDot
import IPRADerivations.Core.EvalTactics

/-! # Rectangular products of polynomial matrices

The coefficient lists have a common declared degree bound. The
result has twice this bound even when the inner dimension is zero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalPolynomialMatrix

open_ipra
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalPolynomialDot (dot)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def body : PTm 3 :=
  let a := fstT (var 2)
  let b := sndT (var 2)
  dot (fstT a) (sndT a) (fstT b) (var 0) (var 1) (sndT b)

def product (A B d r s t : PTm n) :=
  table body r t (pairT (pairT (transpose A r s) B) (pairT d s))

ipra_subst product

theorem lookup (A B d r s t i j : PTm n) (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j t) :
    Γ ⊢[PRAAx] cell (product A B d r s t) i j ≐ dot (transpose A r s) B d i j s := by
  refine (table_lookup body r t (pairT (pairT (transpose A r s) B) (pairT d s)) i j hi hj).eqTrans ?_
  ipra_eval [body]

#print axioms lookup

end LeanProofs.IPRA.Analysis.RationalPolynomialMatrix
