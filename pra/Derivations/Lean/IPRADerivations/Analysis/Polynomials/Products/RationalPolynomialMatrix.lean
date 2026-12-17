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

/-- The first factor is stored by columns, as in a crossed Gram matrix. -/
def cross (A B d h r t : PTm n) :=
  table body r t (pairT (pairT A B) (pairT d h))

ipra_subst cross

theorem cross_lookup (A B d h r t i j : PTm n) (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j t) :
    Γ ⊢[PRAAx] cell (cross A B d h r t) i j ≐ dot A B d i j h := by
  refine (table_lookup body r t (pairT (pairT A B) (pairT d h)) i j hi hj).eqTrans ?_
  ipra_eval [body]

def product (A B d r s t : PTm n) :=
  cross (transpose A r s) B d s r t

ipra_subst product

theorem lookup (A B d r s t i j : PTm n) (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j t) :
    Γ ⊢[PRAAx] cell (product A B d r s t) i j ≐ dot (transpose A r s) B d i j s :=
  cross_lookup _ _ _ _ _ _ _ _ hi hj

#print axioms cross_lookup
#print axioms lookup

end LeanProofs.IPRA.Analysis.RationalPolynomialMatrix
